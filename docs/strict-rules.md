# Strict candidates: admission by rules

`Session.strict_candidate(source)` admits a function when its certificate passes a checker written in Lean
and the emitted definition is proved to be the function that was read. No list of functions or digests is
consulted; the digests in the answer are there to trace a result back to its input.

1. `src/strict.py`, `propose`: reads CPython's syntax tree and proposes a certificate. It has the mode, the
   facts that the caller must establish (by position of the parameter), and the places read and written, in
   program order, and the body with the parameters numbered. It is not trusted.
2. `PastaLean/PyVerify/Strict/Task.lean`, task `certify`: reads the function again, from the IR, into `Fn`, or into
   `Flow` when it has branches, locals or loops, or into `Lists.Prog` when it has lists besides.
   Variables become positions, so a renamed function is the same `Fn`. A function or parameter called `len`,
   `int`, `list`, `range` or `ValueError`, or two equal names, are refused.
3. `Rules.lean`, `check`: the certificate must have exactly the facts, reads and writes of the function, and
   value mode only without write and without exception. The body must be the one read in the IR. One fact too many is refused as well as one missing.
4. The emitted text is elaborated and the kernel checks
   `∀ x₀ …, f x₀ … = Fn.run fn [x₀, …]` (heap mode) or `… = Fn.value fn [x₀, …]` (value mode) for the
   definition `f` of that text, with no other axiom than `propext`, `Classical.choice`, `Quot.sound`.

## Integer functions with branches, locals and loops (`Flow.lean`)

Parameters are exact integers; the body has assignments (`=`, `+=`, `-=`, `*=`), `if`/`elif`/`else` on one
comparison, `for i in range(e):`, `return e`. The emitted definition stays the ordinary one of value mode; it
is a pure function `f : Int → … → Int`. Its three shapes:

```lean
-- only returns in the branches: a term
def sign := fun (n : Int) ↦ if n > (0 : Int) then (1 : Int) else if n == (0 : Int) then (0 : Int) else -(1 : Int)
-- assignments, then returns: nested `let`, the same name again for a new value
def early := fun (n : Int) ↦ if n < (0 : Int) then (0 : Int) else let m := (n +ₚ (1 : Int) : Int); m
-- an assignment in a branch, or a loop: `Id.run` of a `do` with one `let mut` for each name
def weighted := fun (x : Int) ↦
  Id.run
    (do
      let mut x := x
      if h_1 : x < (0 : Int) then
        x := -x
      let mut total : Int := (0 : Int)
      for i in (PastaLean.pyRange (3 : Int)) do
        total := total +ₚ x
      return total)
```

A name bound first in a branch and read after it is hoisted as `let mut c : Int := default`. The state of a
loop, once `simp only [Id.run, bind, pure, dite_eq_ite]` has run, is the tuple of the outer names that its
body assigns, in the order of their `let mut`; `pyRange e` is `(List.range e.toNat).map (↑)` (`pyRange_eq`).

The certified theorem is `∀ x₀ …, f x₀ … = Flow.value fn [x₀, …]` where `fn : Flow` is closed. Names are
slots: parameters `0 … arity-1`, then the other names in the order in which the text binds them. For
`weighted`, `x` is 0, `total` is 1 and `i` is 2:

```lean
{ arity := 1, body :=
  .ite ⟨.lt, .var 0, .lit 0⟩ (.set 0 (.neg (.var 0)) .done) .done <|
  .set 1 (.lit 0) <|
  .loop 2 (.lit 3) (.set 1 (.bin .add (.var 1) (.var 0)) .done) <|
  .ret (.var 1) }
```

`Flow.value` runs it on `Env := Nat → Int`; a loop is `turns step i n env`, the `foldl` of `step` on
`List.range n.toNat`. A property of the loop for every length is an induction on that list; `loop_same`
relates it to the loop of the emitted `do`. The certificate has mode `value`, no read, no write, the fact
`exact-int` for each parameter and `builtin-range` when there is a loop.

`flow_closed`: an accepted function returns on every path and reads no unbound name (its value depends
neither on what other slots hold nor on the default of `Flow.value`). Refused: a name that some path leaves
unbound, a path without return, code after the return, `return` in a loop, a loop in a loop, a target that is
already bound, assigned in the body or read after the loop. Outside of the fragment: `and`/`or`/`not`, chained
comparisons, `//`, `%`, `break`, `range` with a start.

The proof about the emitted definition is searched at each translation: one normal form for both sides, then
for each loop a relation between the tuple and the slots, kept by one turn (`loop_same`) and so for every
length. A search that fails is a refusal; one that succeeds is checked by the kernel. A variable that
is never read (`a = n`) is in the IR and in what is proved.

## Lists with branches, locals and loops (`Lists.lean`)

The parameters are integers and `list[int]`; the function returns an integer or `None`. Besides what `Flow`
has: `xs = [a, b]` or `xs: list[int] = []` (a list made in the function), `xs.append(e)`, `len(xs)`, `xs[e]`,
`for x in xs`, `while a < b:` (one comparison), `i, acc = 0, 0` (constants). A slot is an integer or a list for the whole function. `Prog` is the one syntax, with two meanings:

- `Prog.value` computes on the contents, in `Except PyException Int`; a list made in the function is a value.
- `Prog.run` works on the heap, `Prog.act` the same for `None`: a list is a cell.

**A list made in the function has one name.** The grammar gives it no way out: `ys = xs`, `return xs`,
`sink.append(xs)`, `g(xs)`, `[xs]`, a closure on `xs` are refused with the reason `local-list-escapes`, and
`detail` says which one. The backend refuses them by itself: a list where an integer is expected is an unbound
name for it. A list parameter is never bound again, and a loop does not change the list that it goes through.

**Mode.** `value` if the function returns an integer and appends to nothing but its own lists; `heap` if it
appends to a parameter or returns `None`. The emitted value definition holds the list in an `Array Int`.

**Theorem at each translation.** Value: `∀ x₀ …, Prog.value fn [x₀, …] = .ok (f x₀ …)`. Heap:
`∀ x₀ …, f x₀ … = Prog.run fn [x₀, …]` (or `Prog.act`).

**`IndexError`.** It is an outcome of both meanings. The emitted value definition has no exceptions, and its
index is total: the `.ok` of the theorem says that no index of the function is outside, whatever the arguments.
When this is not proved the function is refused (`an index is not proved to be within its list`, or the loop that
has the index). What the search knows: the tests of the enclosing branches, the length of a literal, and for a
list that grows in a loop the least and greatest number of `append` per turn. Under `--heap` the emitted index
raises (`getItemM`), as `Prog.run` does: the theorem holds whether the index is inside or not, and nothing is asked
of it. Loops in heap mode are refused (`loop-in-heap-mode`): their proof is not written.

**`while`.** Its meaning (`whiles`) counts turns: as many as the distance between the two sides of the test when
the loop is met (`Test.room`). A test that still holds after them is a failure, as an `IndexError` is, so the `.ok`
of the theorem says that the loop ends; `whiles_more` says that more turns change nothing. `while_same` relates it to
the emitted loop: each turn must bring the test nearer to its end. Refused: a loop that may not end, and one whose
end the search does not find, such as `while i != n`.

**Facts.** `allocation-unobserved` when a list is made: making it succeeds, and nobody looks at memory, at the
collector or at the frames. The others are those of the other rules.

Proved once, for every accepted certificate:

- `value_sound`: whatever the aliases between the arguments, the function on the heap ends with the integer of
  `Prog.value` on the contents, or with an `IndexError` as it does (`Ended`: the text, that of an index beyond 64 bits or
  of another, is that of the heap), and every cell that was there holds what it held (`Kept`): the
  lists made in the function leave nothing that the caller can see. `value_sound_from`: no unbound name is read.
- `keeps_run`: a function that makes no list and appends to none leaves the heap as it was, however it ends.
- `writes_sound`: a cell of the caller that changes, even if the function raises, is that of a parameter named by a
  write of the certificate.
- `Prog.refusal_none` (`Task.lean`): the reasons given for a refusal cover `check`.

What value mode saves, on the same functions translated both ways, for the same property (`f` returns this
number; on the heap, also that the cells of the caller stay). Terms are counted as distinct nodes; three general
lemmas on the heap (a cell made, an item added, a cell read) are not counted:

| Function | Lines, value / heap | Term, value / heap | Hypotheses, value / heap |
|---|---|---|---|
| an `append`, then `len` | 1 / 6 | 8 / 888 | 0 / 0, and `∀ H, ∃ K` |
| a literal, an `append` in each branch, `len` | 2 / 13 | 236 / 1407 | 0 / 0, and `∀ H, ∃ K` |
| a list of squares made in a loop, summed in another | 13 / 31 | 745 / 2754 | 0 / 1 (the cell of the parameter), and `∀ H, ∃ K` |

A property of an admitted value definition holds of `Prog.run` by `value_sound`, with no other proof on the heap.

## Lists held in a dict (`Shelves.lean`)

Tried when a parameter is a `dict[str, list[int]]`; the others are integers, texts or `list[int]`. Heap mode only.
The dict is a cell that holds a `PyOrdDict String (Ref (List Int))`: its items are references, so `d["a"] = y`
gives the list `y` a second name and `d["b"] is y` compares cells. `PyOrdDict` (`PyAPI/Heap/Dict.lean`) keeps the
order of insertion: `keys_insert` (a key that is there keeps its place, a new one goes last), `keys_erase`,
`keys_erase_insert` (a key taken out and put back goes last), `get?_insert`, `get?_erase_other`.

Admitted: `d[k]` (a literal key or a text parameter), `d[k] = xs`, `d[k] = [..]`, `d[k].append(e)`,
`xs.append(e)`, `del d[k]`, `len(d[k])`, `len(d)`, `d[k][e]`, `k in d`, `is`, comparisons of integers, names for the
list of a key, branches; the result is an integer, a truth value, a pair of them or `None`. A key that is missing
is a `KeyError`, an index outside an `IndexError`, and both leave the heap as it was then. Refused: loops, a list
as the result, a dict made in the function, a second dict under another name, the other methods of `dict`.

The certificate names places by their text: `v0["a"]`, `v0[v1]`, `keys of v0`. New facts:
`live-dict-of-int-lists` (a built-in dict, its keys of the exact type `str`, its values live lists of exact
integers), `exact-str`, `dict-changes-succeed` (no memory error, no loop over the dict in progress in a caller).

Theorem at each translation: `∀ x₀ …, f x₀ … = Prog.run fn [x₀, …]`, whatever the aliases between the arguments
and the items. Proved once: `writes_sound` (a cell that changes, even if the function raises, is one that a write of
the certificate names; it asks for as many arguments as parameters and, `Apart`, that no cell is a list and a dict
at once), `shelfGet_missing` (`KeyError`, heap unchanged).

## Functions that call each other (`Calls.lean`)

Tried when the file has several functions and nothing else. Heap mode only. Parameters are `int`, `list[int]` or
`list[list[int]]`; the result is `int`, `None` or `list[int]`, and a list comes back as itself, not as a copy. The body is
straight: locals, `xs.append(e)`, `r[k].append(e)`, `len`, items, new lists `[e, …]`, `+ - *`, a last `return` or
`raise ValueError("…")`, and calls of functions of the file, as a statement, as a value or in an argument.

Python's order is the one of the meaning: the place of an `append` before its argument, the arguments from left to right,
each one with the lists as the calls before it left them, then the called function. Its exceptions go out with all that
was written before.

The annotations of a function that is called in the file may be missing: verified facts then give the types of its parameters
([facts.md](facts.md)). Those of the entry are needed.

The entry is the function that no other calls, or the one named by `entry=`. When no other calls several of them, each is
an entry: `entries` has a certificate and a theorem for each, of one emitted text. Refused: recursion, a
function defined twice, a decorator, a default, a name of the file bound again, any other statement in the file, keywords,
branches, other loops than the one below, a list put in another list.

- The certificate has the functions, each after those that it calls, with their bodies and the places that they write;
  the facts of the entry; and one obligation for each argument of each inner call ([facts.md](facts.md)).
- `CallsTask.lean` reads each function again from the IR. A call of a function that it has not read yet is refused: so
  there is no recursion, whatever the certificate says.
- `Calls.table fns n` is the meaning of function `n`, made from those before it. Theorem at each translation, for each
  function: `∀ x₀ …, f x₀ … = (table fns n).int [x₀, …]` (or `.ref`, `.unit`), with nothing assumed on the
  heap: result, final heap and exception are the same, whatever the aliases. It is proved of the emitted definitions, the
  called ones being replaced by their own theorems. A function that touches no list is emitted as a value `f x₀ …`; the
  theorem is then on `pure (f x₀ …)`.
- New facts: `functions-kept` (when a function looks up another one, its name still has the function that the file
  defines), `calls-succeed` (there is room for the frames: when the body of the entry begins,
  for as many more as the longest chain of calls below it, at most one for each other function of the file). It is **supposed**, and
  nothing in the emitted text looks at it: a caller that is already deep gets `RecursionError` from CPython, a result from Lean. The frame
  of the entry itself is the caller's, in every rule. `tests/test_recursion_depth.py` shows both.
- Proved once: `table_good` and `inner_arguments`. From arguments of the declared types, whatever the aliases, each inner
  call is given arguments of the declared types, and the end is a result of the declared type, an `IndexError` or a
  `ValueError`. With a parameter `list[list[int]]` this asks that no cell is a list of integers and a list of lists at
  once (`Apart`).
- `for x in xs:` with nothing but appends in it, in a function that calls none of the file and that none calls. The list is
  read again at each turn, as in Python, so the written list may be the same one ([loops-with-writes.md](loops-with-writes.md)).

A file of one function goes to the rules above as before, unless `facts` or `entry` is given, or those rules refuse it, or the backend
does (an index that nothing keeps inside: here it is an `IndexError`).

## The same with branches, loops, item writes and `pop` (`Blocks.lean`)

Rule `blocks`, tried when `calls` refuses the file. It has what `calls` has, and besides:

- branches, with a `return` on some of the paths; the result may be `bool`; `and`, `or`, `not`, comparisons;
- a parameter that is a `bool`, with the fact `exact-bool` in the entry; `f(n > 2)` and `f(not b)` give one. A truth value is
  no integer here: `n + b`, `b == True` and `f(1)` are refused;
- `a < f() <= b`, any number of parts: each is evaluated once, and none after a comparison that is false;
- `//` and `%`, which may raise; `xs[k] = e`, `xs[k] += e`, `xs.pop()`, `xs.pop(k)`, `xs.remove(e)` (`ValueError` when nothing
  is equal to `e`), on a list that has a name or `r[k]`;
- `&`, `|`, `^`, `~` on integers of any size (`Bits.lean` proves that the runtime computes `Int.land`, `Int.lor`, `Int.xor`, on two's
  complements without an end); `<<`, `>>` and `**` by a constant from 0 to 1024;
- a parameter that is a `list[bool]`, with the fact `live-list-of-bools` in the entry: `xs[k]`, `xs[k] = b`, `xs.append(b)`, `xs.pop()`, `xs.pop(k)`,
  `len(xs)`, `for b in xs:`, and the list as an argument. It is never a `list[int]`, nor the other way ([flag-lists.md](flag-lists.md));
- names bound to a truth value, also one that a loop changes. A name has one kind: an integer or a truth value;
- `for i in range(e):`, `range(a, b)` and `range(a, b, s)` (`ValueError` when `s` is 0), `for x in xs:`,
  `for i, x in enumerate(xs):`, `enumerate(xs, a)` and `enumerate(xs, start=a)`, with `break`, `continue`, `else`, `return`,
  integers that change in the body, writes, calls and loops in it;
- `while c:`, with the same, when its end is proved.

Python's order: in `xs[k] = e` the value, the list, the index; in `xs[k] += e` the list, the index, the item, then `e`,
and the place is looked at again for the write. The name that a loop binds first is not read after it. The
arguments of `range` and of `enumerate` are evaluated from left to right, once, before the first turn: in
`enumerate(xs, xs.pop())` the first number is what `pop` gives, and the loop does not see that item.

**The end of a `while`** (`Term.finishes`). The test, or a part of its `and`s, is `lo < hi` or `lo <= hi` (or `>`, `>=`), where both are
sums and products of integers' names, numbers and `len(xs)`. On each path of a turn that comes back to the test, `lo` goes up or `hi` down, by
constants (`i += 1`, `n = n - 2`) whose sum is at least 1; or `hi` is one name and becomes `hi // c` with `c` at least 2, when the test says
that it is positive. The other names of the two do not change; when a length is read, the body changes no list. A
path that ends with `break`, `return` or `raise` is free. All else is refused with `a while whose end is not proved`: `while True`,
`while n != 0`, `while len(xs) > 0: xs.pop()`, `while a or b`, a step that is a name, a binary search. `during_good` proves that a loop which passes this
ends, whatever a call or the test does to the lists; `nears_run` that a turn brings the two sides nearer. So a function with a `while` may be
called, as the others.

A loop over a list asks for the item at each turn, as in Python, when its body may change a list (`Source.items`): so
a list that grows has more turns. When the body changes no list that was there before (`Block.quiet`), the certificate says
`for v in kept(xs)`, a loop over the items of the start (`Source.kept`). `kept_is_live` and `kept_is_live_else` prove that this does what
the first does. `enumerate` is the same loop with a number: `numbered_is_live`, `numbered_is_live_else`; with a `return` in
the turns, `asked_is_live_out` and `asked_is_live_out_else`; for a list of truth values, `marks_is_live` and `marks_is_live_else`.

A loop with a `return` in its turns has the result in its state, first, `none` until a turn gives one (`Block.loopOut`); what comes after the loop is
done only when it is still `none`.

- `Blocks.table fns n` is the meaning, a tree where each step holds what comes after it. Theorem at each translation: as for `calls`,
  `∀ x₀ …, f x₀ … = (table fns n).int [x₀, …]`, whatever the aliases. The state of a loop is the tuple of the integers and
  truth values that its body changes, on both sides: the loops are equal turn by turn, whether they end or not:
  `for x in xs: xs.append(x)` ends in neither. A function that touches no list is emitted as a value, where a loop without an end would be some value and
  not a run: there `lift_while` asks for the end again, on the emitted turns.
- `table_good`, `inner_arguments` (`BlocksSound.lean`): as for `calls`, with `ZeroDivisionError`, and the `OverflowError` of `pop`, among the ends; and the function ends. They
  hold of the functions without a loop over a list that may change; one with such a loop calls nothing and nothing calls it.
- The same theorems say that a function changes only what its arguments lead to, or what it has made.
- A program with more than 400 paths and steps is refused (`too many paths`), or when the proof takes too long.

`BlocksSum.lean` says what the emitted loops of a sum give, result and heap, so also that they end: `sum_items` for a list,
`sum_range` for `range(n)` (`IndexError` when `n` is beyond the list), `sum_swing` for what goes up and comes back, however
large.

Not read: recursion (CPython stops it with `RecursionError` at a depth that the emitted text does not have: `tests/test_recursion_depth.py`), a `while` whose end is not proved, `range` by name (`step=2`), `for a, b in xs`, slices, `:=`, a list put in another one, lists other than of integers or of truth values, and a
`list[bool]` that a function makes or returns.

## Above the functions

A file may have, above its functions, what changes nothing of what these do (`src/imports.py`): imports, names given to
types, and one text first. They are left out, and what stays is read as before; each character keeps its place. In
general: they are the first statements, with nothing else on their lines; no name that they bind is a built-in one (`import
math as len`), begins with `__`, or is bound twice; and nothing in the file has one of these names, but a type in an annotation.

**An import**: the module is in a closed list of modules of Python (`math`, `typing`, `re`, `collections`, …), and so is each name that is
taken from it: another one could raise. `os`, `helper`, `collections.abc`, `from .m import x` and `import *` are refused.

**A name given to a type**: `Row = list[int]`, `type Row = list[int]`, `Row: TypeAlias = list[int]`. The type is made of `int`,
`bool`, `list[…]`, `List[…]` of `typing` and names given before. In an annotation the name is read as this type. Refused:
`list[str]` or another type, a parameter (`type Row[T] = …`), a type made of itself, two names at once, a name used in a body.

**A text** that says what the file is, as its first statement; and the one of a function, as the first statement of it.

**Names of `typing`**: only `List` is read, as `list`, and `TypeAlias` as above. The others are refused where a type has one, and
`detail` says why: `Optional` and `Union` (the value may be `None`, or of another type), `Any`, `TypeVar` (it does not say which), `Sequence`, `Iterable` (values of other
classes have this type too: a tuple has no `append`), `Dict`, `Set`, `Tuple`, `Deque`, `Callable` (no rule reads such a value).

**A decorator** is refused, each of them. `functools.cache` changes what the function answers and raises for a list;
`staticmethod` gives another object; `typing.final` gives the function back, with an attribute more, but no theorem here says so.

The refusal is `single-function-required`, and `detail` says why. **Supposed**, and in `supposed` of the answer: that the name gives the module
of Python, not a file beside. `strict_candidate(…, beside=["math", …])` takes the names of the files beside: then
this is checked, and nothing is supposed. That the import of these modules shows no effect is known of CPython 3.12 and not proved; the
theorems speak of the functions, not of what stands above them. `split` leaves these statements to the interpreter, and reads the types the same way.

## What is proved

The theorems on a rule (`table_good`, `inner_arguments`) have premises that the theorem of a translation has not. The answer says them in `proved.premises`, each with `proved`
(for `mode="split"`: the premise of its theorem, `h.Faithful p`, never proved; `faithful_met` shows that it can hold, `docs/split.md`):

- `cells-of-one-kind`: no cell of the emitted program is of two kinds (`Apart`, `FlagsApart`). It is proved at each translation that needs it, and `theorem` names it; if that failed,
  `proved` would be false and `why` would say it;
- `different-lists`, with `parameters`: the caller does not give one empty list as two kinds of list, itself or as an item. Never proved: it is for who calls. Python goes on with such a list, and the
  emitted function may raise a `TypeError`.

For the rules `calls` and `blocks`, `proved.hypotheses` says four things apart of these premises taken together. A yes to one is no yes to another:

| Premise | Proof | Consistency | Model | Fidelity |
|---|---|---|---|---|
| `Apart`, `FlagsApart`: a cell is of one kind | at each translation where a function of the file has a parameter `list[list[int]]`, or `list[bool]`, of the emitted `Val`: `file.cells_apart`, `file.flags_apart` | with the others, below | the emitted `Val`, all its values | not proved: that an object of Python is one value of `Val`. An empty list is the known case where it is not: in Python it has no kind |
| One empty list is not given as two kinds | not proved, asked of who calls (`different-lists`). That it follows from `Fit`: `Fit.flags_ints`, `flags_rows`, `ints_rows`, `flags_item`, `rows_item` | with the others, below | `sampleHeap`: the three lists have three addresses | **differs**: Python goes on, the emitted function may raise a `TypeError` (`same_empty`, run in both) |
| `typed fns`: the file passes the check of types | computed by the backend for each certificate | the file itself | the file itself | that the file means this in Python is not proved here: the calls of the tests are run in both |
| `plain`: no loop of the function goes over a list that may change | computed for the entry, `hypotheses.plain`. **When it is false the two theorems say nothing of it**, and `theorems` is empty | the function itself | the function itself | nothing is asked of Python |
| `Fit`: each argument has its type, each list is there | not proved, asked of who calls: the facts of the certificate | with the others, below | `sampleHeap` | not proved: that the memory of Python gives such a heap. Tested by calls. **Differs** for a caller that is already deep: `RecursionError` in Python only (`tests/test_recursion_depth.py`) |
| All together | not proved of a call: who calls has to establish it | at each translation, for the parameters of the entry: `file.premises_hold`, from `premises_hold` | `sampleHeap`: `[5]`, a list that has it as its item, `[True]`; each `int` is 3, each `bool` is `True` | the call of this model, for the first entry, is run in CPython 3.12 and in Lean for each file of `ADMITTED` in `tests/test_strict_calls.py` and `tests/test_strict_blocks.py`, but not for the loops of `calls` that may not end: with one list for two parameters, one of them ends neither in Python nor in Lean |

- *Consistency* says that the premises on the call can hold: with `plain`, the theorems are then not about nothing. It is shown by one heap, and says nothing of other heaps.
- `builtin-len`, `builtin-ValueError`, `append-succeeds` and the other facts on the interpreter are no premises of these theorems: they belong to fidelity, and are only asked.
- The theorem of a translation, `f x₀ … = (table fns n).int […]`, has none of these premises. Nor has that of the other rules. `Shelves.writes_sound` asks for `Shelves.Apart`, which is proved
  at each translation, for one argument to each parameter and a cell that is there before the call; no consistency or model is said for it.

What is proved once for every accepted certificate, in `Rules.lean`:

- `no_write_in_value`: value mode has no write and no exception.
- `value_sound`: with the declared types and lengths, and whatever the aliases, the function on the heap
  returns `Fn.value` of the contents and leaves the heap unchanged.
- `writes_sound`: a cell that changes, even in a function that raises, is named by a write of the certificate.
- `flow_closed` (`Flow.lean`): an accepted function with a flow reads no unbound name and returns on every path.
- `refusal_none`, `Flow.refusal_none` (`Task.lean`): the reasons given for a refusal cover exactly `check`.

What is not proved here:

- that the IR has the meaning of the Python source. The proposer and the backend read two different trees
  (CPython's, and the IR), and any difference in their two readings is refused; this is a comparison at each
  translation, not a theorem;
- that `Flow.value` is what CPython does; `builtin-range` says that `range` is the built-in one;
- that `Fn.run` is what CPython does: `readRef`, `modifyRef` and `listRefAt` are the runtime of `--heap`;
- the facts. `exact-int`, `exact-bool` and `live-int-list` say the exact built-in types: `True` is no `exact-int`, `1` is no
  `exact-bool`, and `live-list-of-bools` says that each item is `True` or `False`; a subclass of `list` with its own
  `__len__` satisfies the annotation and not the fact. `builtin-len`, `builtin-ValueError` and
  `append-succeeds` (no memory error) have no counterpart in the theorems.
- `writes_sound` says of an element `rows[k]` that the cell is one that this place names in some heap, not
  in which one. `append_frame` gives the exact cell for one append.

A refusal gives its first reason; [diagnose.md](diagnose.md) gives all of them.

Tests: `tests/test_strict.py` (without backend), `tests/test_strict_rules.py`, `tests/test_strict_shelves.py`,
`tests/test_strict_calls.py`, `tests/test_strict_blocks.py` (`random SEED`: files at random, run by CPython too).
