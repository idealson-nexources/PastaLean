# One function, a part of it in Lean and a part in an interpreter

`pastalean.split.split(session, source, name)` takes a module and the name of one of its functions, finds what may
run as translated Lean, and gives a program and a decision. It is for an interpreter written in Lean that wants to
run a pure loop of a Python function as compiled code, and to keep the rest, on the same objects.

```python
def mixed(xs, d, gate):
    total = weighted(xs)        # pure: a function of the module, a loop on integers
    d["a"].append(total)        # state: lists and dicts, whose operations have a known law
    y = gate.value              # interpreted: a property, any Python code
    return len(d["b"]), y is d["b"]     # state
```

gives

```lean
def mixed {m : Type → Type} [Monad m] {V : Type} (rt : PastaLean.Split.Runtime m V) (v0 v1 v2 : V) : m V := do
  if ← rt.quiet then rt.frame [v0, v1, v2] fun fr => do
    -- state
    let t1 ← rt.load "weighted"
    -- pure
    let t2 ← rt.region t1 "weighted" ["len"] [.ints] (fun gs => weighted_array (PastaLean.Split.intsAt gs 0)) [v0]
    let mut v3 := t2
    rt.put fr 3 v3
    -- state
    let t3 ← rt.item v1 "a"
    rt.append t3 v3
    -- interpreted
    let t4 ← rt.attr v2 "value"
    let mut v4 := t4
    rt.put fr 4 v4
    ...
  else rt.whole [v0, v1, v2]
```

`Runtime` (`PyAPI/Split.lean`, which imports nothing) is the interface, a parameter: a record of operations in the
monad and on the objects of the interpreter. PastaLean has no implementation of it, only the model below.

## The regions

| Region | What it holds | Where it runs |
|---|---|---|
| pure | the call of a function defined once at the top of the module, annotated with `int` and `list[int]`, that the rules for lists admit in value mode ([strict-rules.md](strict-rules.md)) and that makes no list | the emitted definition, on an `Array Int` |
| writes | the call of such a function that appends to its one list (below) | the emitted definition, on a heap that holds this list alone; then `append` of `Runtime` |
| expression | `+ - *` on integers, two operations or more, whose parts are any expressions below (after) | the emitted expression, on `Int` |
| state | the read of a global name, `d["k"]`, `len`, `.append`, `is`, `+ - *`, comparisons, `if` | the operations of `Runtime` |
| interpreted | the read of an attribute, `d[k]` for any `k` but a constant text, a method, or a function or class that is not translated, called with arguments by position | the interpreter |

A state operation on an object of another kind, or on a key that is not there, is the interpreter's too: the region
says what is expected, not what is assumed.

## A region that writes

```python
def enter(log: list[int], plate: int, fee: int) -> int:
    log.append(plate)
    log.append(fee)
    return fee * 2

def arrive(log, queue, fees, zone):
    return enter(log, queue.pop(), fees[zone])     # `pop` and `fees[zone]` by the interpreter, then `enter` in Lean
```

gives, for the call of `enter`,

```lean
rt.writes t1 "enter" [] [.ints, .int, .int]
  (fun gs => PastaLean.Split.appended (fun r => enter r (intAt gs 1) (intAt gs 2)) (intsAt gs 0)) [v0, t3, t4]
```

`appended` (`PyAPI/SplitOwn.lean`) runs the emitted `enter`, the same text as for the rules with a heap, on a heap of its
own that holds the content of the list, and gives the result and what was appended. `Runtime.writes` asks what `region`
asks, then appends these integers to the list of the interpreter, one by one. The interpreter runs no other code between
the questions and the last `append`, so nothing can be seen half done.

The function has exactly one list among its parameters, so that no two of them can be the same list; the caller may
share its lists as it likes. It is straight code: branches, integer locals, `append`, `len`; no loop, no index, no list
made, and each path returns an integer. So it raises nothing. The whole list is copied for each call.

## A region that is an expression

```python
def settle(seats, price, rebate, log):
    ticket = Ticket(seats, price).cheaper(rebate)      # the class is left to the interpreter
    due = ticket.seats * ticket.price - rebate
```

gives, for `due`,

```lean
rt.arith "expression 1" (.bin .sub (.bin .mul (.leaf 0) (.leaf 1)) (.leaf 2)) (fun n => ((n 0 * n 1) - n 2)) []
  [do …; rt.attr v4 "seats", do …; rt.attr v4 "price", pure v2]
```

The parts are evaluated once each, from left to right, as in Python: reading `ticket.seats` may run code that changes
`ticket.price`. Each is looked at when it is there. When all are exact integers, the function in Lean gives the result.
At the first that is not (a `bool`, a `float`, an object with `__mul__`), the interpreter goes on from that very place:
the numbers before it are kept, nothing is evaluated again, and the operations are those of `Runtime.bin`, in the order
of Python.

This is a small region: two operations on integers. It costs more than it saves, and the certificate says so. The
expression of one operation is a state operation, not a region. `certificate["expressions"]` lists the regions by their
text, `expression 1` first; `Runtime.note` tells whoever watches which one ran, and which one was left. It does nothing:
in the model it is `pure ()`, so the proof does not speak of it.

## A function that captures a variable

```python
def judge(notes):
    class Judge:
        @property
        def verdict(self):
            notes.append(1)         # reached by no object that the split function is given
            return len(notes)
    return Judge()
```

A file with such a function is refused: `closure: `verdict`, line 5, captures `notes``. So is a `lambda`, a generator
expression, or a method with `super()`, which captures `__class__`, wherever it stands and whether or not something calls
it: the text does not say which function an attribute will run. `captures` asks this of Python's own symbol table
(`symtable`). A list, set or dict comprehension runs where it stands, and is no such function; nor is one that takes the object as
a default value, or that reads a global name.

The theorem below does not need this: it holds for any `Runtime`, whatever a property runs. The refusal is for who goes on
from it to the memory of the interpreter: the variable is in a cell, for which `Runtime` has no operation and no law. Only
the text of the file is read: a function of another file that captures, or one made by `exec`, is not seen.

## The order

Python looks the name `f` up, then evaluates the arguments, then calls the object that it found first. An argument may
bind the name again: in `weighted(gate.value)` or `len(d["b"])`, where `d` is of a class with its own `__getitem__`. So
the program has `rt.load "len"` before the argument, and `rt.call` and `rt.region` take the object, not the name. The
operands of an operation go from left to right. `append` is looked up on the list before its argument, which is
therefore a name or a constant: it runs no code. The names that a pure function reads itself are looked up while it
runs, when no other code does: they are looked at where it begins.

## The locals

The end of an object may run code (`__del__`, a weak reference), and a local keeps its object alive in Python, also when
nothing reads it any more. The compiler of Lean lets a value go after its last use. So the program opens a frame with the
arguments (`rt.frame`) and gives it each local where it is bound (`rt.put`, with the index of `co_varnames`). The
interpreter lets the old object go where a local is bound again, and the others in the order of the frame, after the
result is computed. When an exception goes out, its traceback holds the frame: the locals go with the exception, not
before.

## What is looked at when the program runs

- At the entry: nobody traces, and there is room for one more frame (`quiet`). Else the interpreter runs the whole function, before any effect.
- Where each pure region begins, `region`: `quiet` again; the object that is called is the `weighted` of the module,
  with its code (`kept`); the builtins that it reads are what they were (`still`); the arguments are exact integers and
  exact lists of exact integers (`given`). Else the interpreter makes that call.

**The name bound again, a list changed.** The property may bind `weighted` again, put a text in `xs`, or begin to
trace. A pure region before it has run already, as in Python. One after it looks again: it then sees the new list, or
leaves the call to the interpreter, which calls the new function. So the split needs no rule that forbids a pure
region after an interpreted one.

## What is proved

`Strict/Split.lean`, once:

- `Host` is any interpreter. It has a state of its own and, for every operation that the known laws do not cover, any
  function of the whole world: its own state and the shared cells. It may append to `d["a"]`, count, bind names, raise.
- `Prog.python` is what Python does: at a pure call, while nobody traces and the names are what they were, the text of
  the function runs on the cells (`Lists.Prog.run`); otherwise the host says what happens.
- `region_sound`: a pure region gives the value of the call and leaves the cells as they were.
- `writes_sound`: a region that writes gives the value of the call, and leaves the cells as the call does: `run_gives`
  says that what such a function returns and appends depends on the content of its list only, not on the heap.
- `arith_sound`: a region that is an expression does what its operations do one by one, in the order of Python, for all
  parts: the same value or exception, in the same world. Its induction (`arith_go`) is the case of a part that is no
  integer: what goes on from there, with the numbers that are known, is the whole expression.
- `split_sound`: for every host, all arguments and every world, the split function ends as the interpreter that runs the
  whole function does: the same value or the same exception, in the same world. So what was written before an exception
  is there, and nothing after it has run (`stops`).

For each split, by the kernel, on the emitted text itself, with no other axiom than the three standard ones:

1. `Prog.value weighted [xs] = .ok (weighted xs)`: the loop ends and no index is outside;
2. `weighted_array xs = weighted xs.toList`: the text on arrays is the one on lists;
   For a function that writes, in place of 1 and 2: `enter r x y = Prog.run enter [r, x, y]` on that heap, and the
   region gives what this run returns and appends (`Writes`);
3. `mixed rt v0 v1 v2 = Prog.split rt p codes [v0, v1, v2]` for every `rt` in every lawful monad;
4. `∀ h, h.Faithful p → ∀ v0 v1 v2, mixed h.runtime v0 v1 v2 = h.whole [v0, v1, v2]`.

`Faithful` is the hypothesis on the interpreter: where nobody traces when the function starts, running it whole does
what `Prog.python` says. `faithful_met`: any host can be completed so that it holds.

The certificate says the body, the regions, the checks, the hypotheses and the cost. The backend reads the function
again from the IR, computes them again and refuses any difference (`Strict/SplitTask.lean`).

## What is not proved

- That `quiet` looks at the room for a frame: this file has no notion of depth, so it is a duty of the `Runtime`. A region runs its function with no frame; an
  interpreter that does not ask gives a result where CPython raises `RecursionError`. One frame is enough: a function that calls another one is no pure region.
- `runtime-laws`: that the `Runtime` of a real interpreter does what `Host.runtime` says, in particular that `quiet`,
  `kept`, `still` and `given` run no Python code and say the truth. That is for the interpreter to prove or to test.
- `faithful-interpreter`: `Faithful` itself. It leaves out what the frame shows besides its locals: the program does not
  say which line runs, and a trace that an interpreted region sets on the frame, or a tool of `sys.monitoring`, sees
  nothing of the rest of `mixed`.
- When a value that no local receives is let go: the object that `gate.value` gives as a statement, or the argument of a
  call. Python and Lean both do it after its only use, but nothing in the model says so. Between several such values that
  an exception leaves, the order is not known. Other threads and signals are not in the model either.
- That the compiler of Lean gives what the term says, and that memory suffices.

## The cost

`cost` in the certificate counts what can be counted without a run: the lists read whole (`copies`), the pure
functions with a loop (`loops`), the operations given to the interpreter (`handed`); `remark` says it in words. The
content of a list is copied to an `Array Int` where a pure region begins, one step for each item: a gain only when
the loop does more than that. A pure function without a loop costs more than it saves. Nothing is measured here.

## Refused

The called function writes otherwise than above, makes a list, reads an attribute, has an index or a loop that is not proved; it is
decorated, defined twice or bound again by the module; its name is a parameter or a local; the argument of `append` is
more than a name or a constant; `d["k"] = v`, `del`, `+=`, a slice, a call with keywords, loops, also one over a list whose body holds a
pure region, `try`, `yield`, `and`/`or`, a condition that is not one comparison; a name that a path leaves unbound; no
pure region at all; a call of the function itself.

A function of the module that is not called as a pure region is given to the backend by its name only: what the front
end does not read there (`global`, `yield`) refuses that function, and no other.

Tests: `tests/test_split_closures.py` for the refusal of a captured variable, and `tests/test_split.py`. The programs run with an interpreter written in Lean for the test, whose property
does all of the above, against CPython. Programs made at random run on objects that note each operation, the reads of
global names included: the split does the same operations in the same order.
