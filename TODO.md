# TODO

Open work, newest concerns first within each section. Delete an item when it is done; add one when
something is found to be missing.

## Refute (counterexample search)

Roadmap (from the CrossHair / search-based testing / hybrid fuzzing research). Done: coverage-guided
search over an instrumented copy (`Coverage.lean`, `Instrument.lean`, `PyArb.mutate`, branch distance +
operand splicing), `partial def`s instrumented as unsafe copies (one mutual block), distances for floats,
list `==`, set `==` and list membership, plateau solving (`solvePlateau`: the closest inputs to unreached
branches keep their shape, `grind` solves their integer leaves), input-to-state splicing (operands filed
per branch; new-coverage and closest-yet inputs queue splices, `CovState.pending`) and `taste?` proving
obligations no witness violates (`tasteProves`, also in `refute?`/`#refute`). Next:
- **SMT step (`--smt`, `Refute/Smt.lean`, `docs/smt.md`)**: off by default. Keep one solver process
  alive per backend (`push`/`pop`) instead of a spawn per query (~80 ms of the ~90 ms median); translate
  `List Int` binders as SMT sequences (cvc5 `Seq`) so list-shaped obligations get models too; `str(n)` /
  `int(s)` (`str.from_int`/`str.to_int` with Python's sign rules). `unsat` is never used: a proof needs
  lean-smt (prototype `PastaSmt/`, worktree only, not merged).
- **Plateau solving mid-search.** Seeds are solved after the search ends; feeding solved seeds back
  into the running loop (corpus) would let it continue from them. Seeds with no integer leaf (strings,
  booleans) are skipped: solve string leaves too (length constraints first).
- **Aggregate properties beyond loops.** Branches in a loop get "every hit goes this way" goals (summed
  distance), which solved `find_5_times`; a property over a whole collection with no branch per element
  (`sorted(xs) == xs`, a `sum`) still has only the final comparison's distance.
- **Structurally/well-founded recursive definitions** are still called uninstrumented (their compiled
  code is not in the environment); only `partial` ones are copied.
- **Distances must not change the program's observable behaviour.** `a and b` / `a or b` distances now
  short-circuit like the program, and errors a distance records are discarded; a distance over a
  comparison whose operands are expensive (a library call) still re-evaluates them: cache the operands
  the decision computed instead of recomputing them in the thunk.
- **Choice-sequence shrinking and mutation** (Hypothesis/Zest): one representation for generate,
  mutate and shrink.
- **Distances for more operators.** `≠` (`Ne`) had none, so every inequality was a blind search
  (`n * n ≠ 1764`: 70k tests → 78 once added, with distance-scaled `PyArb.climb` moves). Check the other
  decision shapes the same way: `Nat.ble`/`Int.decLe` forms, `%`, membership in a `Std.HashMap`/`PySet`.
- **Mutation benchmark** (`PastaBench/pbt_bench/mutants.py`): the main measure from now on — kill rate
  over mutants whose contract a test input violates (58/58 at 80 problems × 2), and originals refuted
  (5/80, all listed in `contract_gaps.json`: missing `Requires` such as "adjacent elements differ").
  Still open: `ValidDate`'s slicing type errors (translation).
- **Crossover** (`PyArb.crossover`, used by the coverage search) solved a conjunction no single branch
  steers toward (`FileNameCheck`: three digits AND a valid name → `'b207.exe'`); structures other than
  strings, lists and tuples still use the default (keep the first value).
- **Fix the PastaBench contracts refute broke** (`PastaBench/pbt_bench/contract_gaps.py`, report in
  `PastaBench/pbt_bench/results/contract_gaps.json`): 33 of 464 solutions. Most lack a `Requires` the
  problem states (distinct / positive elements, a rotated sorted input, a digit string, untyped parameters
  that admit `None`); some are wrong outright (`MirrorReflection`: "result 2 whenever p != 1";
  `CountTestedDevices`; `MaxSumOfAPairWithEqualSumOfDigits`: "always -1").
- **Held-out evaluation**: `PastaBench/pbt_bench/heldout.py` (CrossHair's own examples). Misses:
  `getattr` with a computed name, contracts on methods (`__eq__` with `self` symbolic) and `abc.ABC`
  bases, aliasing inputs (the same list twice; value semantics cannot express it).
- **Per-type compilation of the search.** `evalExpr` specialises `runSearch`/`checkIO` to each binder
  type, which costs up to seconds per obligation for heavy instances (the `taste?` pre-check now passes
  `plainStrategy` so it compiles only the small loop). Running the precompiled generic code instead
  (`@[nospecialize]`, or the instance behind a `@[noinline]` call) made generators miss the
  per-search pools (`ctorPool`): the unspecialised path apparently reads a different copy of the
  `initialize`d refs. Find out which copy each path reads; with one shared copy the search could skip
  per-type compilation entirely.

- **Relational inputs.** Binders are drawn independently, except that a binder replays the previous
  one's random state a fifth of the time (equal values of one type), dates/timedeltas derive from
  constructor literals, and dict keys from pool strings. Still open: a list and a valid index into it,
  a value derived from another by an operation (`b == a + 1`), relations across different types.
- **Plausible coverage.** Plausible is the primary engine; obligations it cannot take (no runnable
  `Decidable`, no `PyArb` for a binder type) fall back to the enumeration/random search. Give every
  input type a `PyArb` (user classes get generated instances already; check `PyAny`, nested dicts,
  sets, tuples) so the fallback is only for per-case deadlines.
- **Cancelling a stuck evaluation.** Both engines have per-case deadlines (`runPlausible` watches
  Plausible's latest draws, `runSearch` the case in flight) and report the input as non-terminating, but
  the evaluation keeps its thread until the driver restarts the backend (`busy`; ~3 s per restart, and
  a chunk cut off at Plausible's deadline counts too). A fuel-bounded twin would make runs cancellable.
- **Stdin mode input generation** is still Python-side (`src/refute/stdin.py`); move it to Lean.
- **`taste?` pre-check cost**: PALC went ~89 s → ~120 s with the grind pre-check (now ~117 s, with
  Plausible off in the pre-check); tune its budget.
- **Python errors the runtime turns into defaults.** A runtime function that returns a value where
  Python raises hides the error from refute's runnable twin (`xs[::0]` returned `[]` until it became a
  `pyPanic "ValueError: …"`, which is what let `FaultyKeyboard`'s mutant pass). Audit `PyAPI/` for the
  rest (`yields`/`returns default` docstrings).
- **Guard-directed generation** beyond lengths: string/list lengths are drawn from pool integers
  (`len(v) == 3`), but other guard shapes (`sorted`, ranges `a < x < b`, non-empty, membership) are
  still left to chance; read them off the guard and generate inside them.
- **`assert` in the runnable twin**: dropped, so `pastalean run` ignores a failing assert that CPython
  raises on. A pure runtime check is erased as dead code (`let _ := check x`), so it must travel as a
  value (`PyExcept`); refute does this only for the helpers its preconditions call (`_asserts_raise`).

- **What a `list[bool]` cannot do yet in the rule `blocks`** (`docs/flag-lists.md`; each has its case in `FLAGS_OUT`, `tests/test_strict_blocks.py`): a list
  that the function makes (`[True, n > 2]`, `[]`) or returns; `xs.pop()` whose value nobody uses; `remove`, `enumerate`; its length in the bound
  of a `while` (`while i < len(xs)`), which `Term.sizes` reads for lists of integers only.
- **Recursion in the strict rules**: a proof that it ends is not enough. CPython raises `RecursionError` after some 1000 nested calls, and the emitted text does not:
  `f(5000)` for `1 + f(n - 1)`, `f(2 ** 1200)` for `1 + f(n // 2)` (`tests/test_recursion_depth.py`). A rule has to give a bound on the depth, proved, that who uses the
  theorem compares with the room that is left; or say that the room is supposed.
- **A variable that is a boolean and a number**, `x = 3` then `x = n > 1`, is `1` and not `True` in Lean. The default translation refuses it where the variable is read elsewhere than in a test, an operation on
  numbers or a comparison, when the inference says of one of its values that it is a boolean (`two_types` in `src/transpile/one_name.py`). It refuses an `x: bool` that is given a number by a statement of the
  function, and is then seen; `x: bool = 1`, `x: bool = n`, and a parameter `bool` that is given 1 pass, and show `True`.
    So are a conditional expression, `n and n > 1`, a display that is made a text, an argument or a default for a parameter `int`, a field, a function that returns both, and a boolean with a sign.
  - Not seen, and wrong when shown (`1` for `True`): a list of numbers to which a boolean is added (`append`, `xs[i] = …`), or that has one and is read by an item, a loop or `join`; `max(0, n > 1)`, `min`,
    `sorted`, `reversed`, `d.get(2, False)`, `{n > 1: 2}`, `json.dumps`, `Counter`; `t = g(n)` where `g` says `-> int` and returns a boolean; a `list[int]` that is given booleans, `yield`, `Optional[int]`, the
    default of a field; `g = lambda k: k` called with a boolean and with a number.
  - Also not seen: an argument of a function that is not in the module, or has its name twice;
    `x |= n > 9` after one of these; and what else the inference has no type for. An `int` given to a parameter `float` is `5` and not `5.0`.
  - Refused, and right: `g(x)` where `g` gives its parameter `int` back and the result is only counted with, the key of a dict that is only read, an index of a list whose type the inference
    has not, `sum([x], 1)`, `round(x)`. An `x: bool` that is given a number is refused too: its
    annotation is wrong, and what Lean makes of it depends on the heap and on what is called.
- **A method that changes its object and gives a value**, `self.k += n` then `return self.k`: by value it gives the object too. Called elsewhere than on a variable, in a statement of a function, it is refused:
  `print(A(2).g(5))`.
- **`(lambda: n)()`, `fs[0]()`**: a call with no argument of what has no name is the function itself in Lean, and is refused (`called_with_nothing`, `src/transpile/one_name.py`).
  So is a `lambda` that has a name, or none, called without the arguments that have a default. Not seen: `fs[0](0)` for `lambda k, w=w: w + k`, which is a function in Lean and not a number.
- **An attribute of a class read from the class**, `class P: x: int = 3` then `str(P.x)`, shows `<function>`.
- **An import in a branch, under a name that has another meaning**, is refused where the name is read after the branch (`read_after`, there): Lean forgets it.
- **A loop variable read after its loop** is refused in the default translation (`read_after`, there), unless the variable was assigned before the loop: Lean has forgotten it, and reads the name that is around, or
  a default. It has to be one variable, and an error where Python has not bound it.
- **A function or an iterator that keeps a variable, which then changes**: Lean keeps the value, and Python the variable. `kept_then_changed` (there) refuses `for w in xs: fs.append(lambda k: w + k)`, and
  lets pass what is used before the change. Not seen: a variable of a function further out than the one around, an object that changes under another name.
  By value, an iterator that has a name has the list as it was: refused when the list changes before the iterator is used. Not seen, and wrong: with a heap, the same (`g = (y for y in ys); ys.append(3); sum(g)`); and the views of a dict (`g = d.keys(); d[3] = 4; len(g)`), an iterator
  that is used twice (`sum(g) * 10 + sum(g)`, `a = next(g); a * 100 + sum(g)`), a change in the statement of the use (`ys.pop() * 10 + g(0)`, `(n := 5) + g(0)`), and `r[a.inc()] = a.k`, where Python reads `a.k` first.
  Refused, and right: a function that is kept and not used after the change.
- **More ends of `while`**: a length that goes down with `pop`, a binary search, a step that is a name known to be positive.

- **Three `tests/test_refute.py` cases are known to fail**, in `tests/refute_known.txt`, which the test compares with what the report says:
  - `str_keyed_dict.py:bump`: never tested, `no Decidable instance for runPure (pl_chk_bump …)`. Suspect the threaded
    return (`bump` hands back `(d, d)` and `obligations.py` renames `__return__` with no idea that the value moved to `.1`).
  - `version_compare.py:compare_versions`: never tested, the kernel refuses the statement: the precondition is a function
    of `PyAny`, and is given a `String`.
  - `assert_precondition.py:headline`: Lean finds the counterexample, and the replay in Python needs the optional `icontract`.
- **`pastalean refute` stops on the clock**, 4 s and half a millisecond for each test: on a slow machine `regex_near_miss.py` and `exponent_sign.py` are then
  missed (2 417 tests of 20 000). The test gives it the time, and its number of tests is what ends a search; who uses the command has to do so (`time_ms`).
- **A tuple whose last part is a tuple, shown where its type is not known**: `print`, `str`, `len`, an f-string, `raise` and `==` refuse
  `(a, (b, c))` when `src/transpile/tuple_shapes.py` knows the type (names with an inferred type, literals, `items`, `enumerate`,
  `zip`, comprehensions, `map`, annotated functions and methods). A field of an object, a lambda, `next(iter(d.values()))` or the result
  of a function without annotation may still print `(a, b, c)`. A tuple of one is refused where it is made. `+`, `*` and a loop on a
  tuple are refused where its type is known.
- **`tuple(xs)`, `combinations`, `permutations` and `product` give lists**: refused where they are shown and their type is known, as `()` is.
- **By value, outside of a `try`, these fail without a word** ([docs/value-errors.md](docs/value-errors.md)): `assert`, `a, b = xs` with a list
  that is too long, an operation whose result is never used. `PastaBench/pastaeval.py` starts its programs itself and does not stop at a panic.
- **A method that prints or reads is refused by value**, and Lean refuses it with `--heap`. One that raises too, or that calls a function
  that prints, is refused by Lean.
- **`--heap`: `xs.extend(<generator>)` adds all or nothing**: refused in the `try` itself, not in a function that the `try` calls.
- **`--heap`: a generator is evaluated where it is made**: `g = (zs[i] for i in r)` before a `try` raises there.
- **By value, a loop over a list of lists gives copies**: `for r in c: r.append(1)` leaves `c` as it was, without a word.
- **A slice of a tuple is a list**: `print(t[1:])` prints `[1, 4]`, without a word.
- **`SystemExit` that nobody catches** is reported as any other exception; the exit status is 1.
- **`e.args`** is refused.
- **`--heap`: what lives in a cell has no text and no `==` where the generator does not know that it is a list or a dict**: a name bound by
  a loop over a tuple or over a list of lists, an item of a tuple, a list that holds lists. Lean refuses the program (`failed to
  synthesize PyPrintable (Ref …)`); it used to print `{ addr := 0 }` and to compare by address. To take them, a text and an `==` that
  read the heap (`tests/test_heap_identity.py`, `OTHERS`).
- **`test_libraries.py`: `datetime_basics.py` and `datetime_zones.py` fail** on the text of error messages. The runtime has
  other words than CPython 3.12 (`day 29 must be in range 1..28 …` for `day is out of range for month`).

## Libraries

- **`zoneinfo`**: `ZoneInfo("America/New_York")` via `Std.Time`'s tz database. Needs `datetime`'s
  time zone to become "offset at an instant" (a `tzinfo` with rules), `utcoffset(dt)`/`tzname(dt)`
  taking the datetime, `fold` for ambiguous local times, and an opaque rules value in the provable twin.
- **`datetime`**: `strptime`; float arguments to `timedelta` (`timedelta(hours=1.5)`); `isocalendar()`,
  `fromisocalendar`, `fromtimestamp`, `utcfromtimestamp`; `%U %W %G %V %c %x %X %z %Z` in `strftime`.
- **`json`**: `load`/`dump` (file objects), `object_hook`/`object_pairs_hook`/`default`/`cls`,
  `NaN`/`Infinity` (floats are exact rationals; reals with infinities are not modelled), a user `dict`
  passed to `dumps` comes out in `Std.HashMap` order rather than insertion order.
- **`re`**: possessive quantifiers and atomic groups, Unicode classes beyond ASCII, callable `repl` in
  `sub`, `finditer`, `subn`, `Pattern.groups`/`groupindex`, `Match.groupdict`, `re.error` details.
- Class-library declarations (`Libraries/datetime/Mapping.lean`) are JSON written by hand-maintained
  tooling; a checker that they agree with the Lean signatures would catch drift.
- **`heapq.nsmallest` / `nlargest` convert but are not dispatched; `merge` is out of scope.** The
  stateful iterator they need — `it = iter(xs)` partly drained by `zip(range(n), it)` and resumed by
  a later `for elem in it` — is now modelled by `src/transpile/stateful_iter.py`, which rewrites such
  a name into a CURSOR holding the elements not yet produced. CPython's `nsmallest` body translates
  and runs correctly (`example_scripts/libraries/heapq_nsmallest.py`). What is still missing is the
  LIBRARY side: `heapq/Mapping.lean` maps no `nsmallest`/`nlargest`, so `heapq.nsmallest(...)` still
  degrades, and `Libraries/TypeBehaviour.lean` deliberately promises no type for it. Two shapes of
  the CPython text also resist: the `object()` sentinel plus `is` test in the `n == 1` short-cut, and
  the empty-heap exit `return result`, which returns a list of PAIRS where every other return gives a
  list of ELEMENTS.
  `merge` needs more than a cursor: bound methods that alias and mutate their receiver (`h.append`,
  `it.__next__`, `next.__self__`) and a heap element holding a callable, which `PyAny` has no arm for
  and cannot grow one (it needs `DecidableEq` and `Repr`, which Lean has for no function type).
  Generators are NOT the obstacle — `PyGens/Transform/GeneratorLower.lean` handles `yield` /
  `yield from` and copes with `merge`'s body shape; `merge` is refused today only by a syntactic
  `while True` guard that cannot see the loop exits by a propagating `StopIteration`.

## Translator

- **Cyclic lists.** The opt-in `--cyclic --heap --strict` run backend lowers dynamic list
  graphs, identity and iteration over fresh lists. It buffers JSON output until success.
  Live iteration over an existing mutable object, arbitrary print, dynamic dispatch,
  caught exceptions, mixed element comparisons and proof/run twins remain outside this mode.
  Extend the checked IR before widening admission. No automatic selection in value mode.

- **Heap references in list updates.** A local array temporary can reach `modifyRefM` without
  allocation or a Storable instance. Typed nested list indexing now follows checked edges.
  An argument may write to the receiver, replace the edge that led to it, or raise: the receiver
  is kept as a reference, then the arguments run, then the list is written from what it holds
  (`tests/test_heap_order.py`). Cover slices, rebinding in control flow and list comprehensions before widening the fragment.

- **Cyclic lists: what is refused at run time.** `==` between lists and `is` between integers
  answer `Unsupported`, which is no exception of Python. Structural equality needs a check of
  the depth that CPython reaches (`RecursionError` on a cycle).

- **Types written in a source** ([docs/annotate.md](docs/annotate.md)). Only modules that hold `def` and nothing else, with
  headers on one line. `strict_candidate` and `diagnose` read `"list[int]"` as `list[int]`; a file with `modules` or `summaries`
  (`src/modules.py`) and `split.py` do not yet.
- **Above the functions** (`src/imports.py`, `docs/strict-rules.md`). `Optional` needs a rule on `None`, `Dict` one on dicts. A file with
  `modules` or `summaries` refuses `import math`, a name for a type and a text at its top. A decorator needs a proof that it has no effect.
- **Strict candidates** ([docs/strict-rules.md](docs/strict-rules.md)). The rules cover one straight
  function (exact integers with `+ - *`, `len`, `append` at a parameter or at a constant element of it,
  `ValueError` with a literal) or one function on integers and lists with branches, locals and loops over
  `range(n)` or a list, or one function on a `dict[str, list[int]]`, or functions on lists that call each other,
  with branches, loops, item writes and `pop`. Missing: `return` in a loop, `while`, calls next to a loop that ends only
  when two lists are not one ([docs/loops-with-writes.md](docs/loops-with-writes.md)), two names for one list outside of a dict, an index inside its
  list for a reason that needs an invariant, a loop over the keys of a dict, recursion,
  and a check of the facts where the function is called.
- **A function without list that raises, called in heap mode**: `def no(n: int) -> None: raise ValueError("x")`, and
  `no(1)` in a function that writes in a list. `no` is emitted in `PyExcept`, whose `IO` has no way into `HeapM`: Lean refuses
  the text. An item of a list display (`[1, 2][0]`) in heap mode has no `PyGetItem`: refused by Lean as well. So is a list display
  in a program where no annotation speaks of lists (`len([1, n])`): `Val` has no place for it.
- **`pop` in a branch of a ternary, value mode**: refused by Lean (an unknown name). In heap mode it works.
- **Split functions** ([docs/split.md](docs/split.md)). `split` finds the pure calls of one function and leaves the rest
  to an interpreter. Missing: loops, `try` and `d[k] = v` around the regions, a pure loop written in the function itself
  rather than called, arguments of `append` with effects, an implementation of `Runtime` here, the line that runs.
  A pure function with `for i in range(len(xs))` and `xs[i]` may be refused because the proof takes too long (`while` is proved).
  A captured variable: refused by the text of the file; a law for such a cell is missing.
- **Texts made before this version** lack a statement `y = o.attr` or `y = x` when `y` is bound once in the function
  and never read: the front end took `y` for a second name of a function (`resolve_call_only_aliases`) and dropped it,
  so a property or a missing attribute went unseen. It now does so only for a name that is called. Of the 1282 Python
  files of the examples, the tests and PastaBench, two had such a local:
  `example_scripts/libraries_py/scipy_members.py` (`p = constants.pi`) and one of our own. A name that is called is
  still replaced: `f = o.attr; …; f(x)` reads `o.attr` at the call, not before.
- **An operation that fails gives a default.** `--heap` raises as Python does, or the program is refused, for an
  index, a key, `%`, `//`, `/`, `**`, `<<`, `>>`, `divmod`, `range` and slices of step 0, `assert`, `int`, `float`,
  `chr`, `ord`, `min`/`max`/`next` of nothing, `index`, `remove`, `split("")`, and `v[i]` on a text, a tuple or a new
  list (`Heap/Items.lean`, `Heap/Checked.lean`, `Heap/CheckedCalls.lean`; the driver stamps `_may_fail` unless
  constants show that it cannot fail), and for `math.sqrt(-1)` and the like, `reduce` of nothing, `pow` with a
  modulus, `round` of what is no number and `a, b = v` of a list of another length. What still goes on in heap mode: a
  float and an integer that no float holds, in `+ - * // %` or a comparison (0.0 is taken, with a message on the error
  stream). A digit or space outside of ASCII in a number, `int(s, 0)` and `chr` of a surrogate end with `Unsupported`,
  which is no exception of Python. Value mode, without `--heap`, stops at them ([docs/value-errors.md](docs/value-errors.md)). The strict rules admit none of them (`FAILING` in `tests/test_strict_rules.py`).
- **Heap mode loses writes to locals made in a `try` that raises**: `t = 0`, then `try: t = 1; t = int(s)`: the handler
  sees 0. The body of `try` is one action, whose state the exception does not carry.
- **Heap mode, refused around operations that may fail**: in a `lambda`, in a generator given to `any`, `all` or
  `next` (Python stops at the first answer), in both the test and the element of a comprehension, in a statement of
  the module itself; `int` and the like given to another function than `list`, `tuple`, `set`, `sorted`, `sum`, `min`
  or `max` of a `map`; `2 ** -1`, a float in Python, ends with `Unsupported`. `**` of negative exponents needs a
  result type.
- **Where a float decides** (`TranslationResult.float_decides`, `docs/trust.md`), the mark is made by a rough reading of
  the text (`src/transpile/float_decides.py`): function by function, from above, and no float of a class or of a
  library other than `math` is known. It is no part of the theorems.
- **A list that holds itself** is refused with its line when the names of one function show it
  (`src/transpile/self_holding.py`); through a call, an attribute or an item, Lean refuses the text.
- **Messages of errors that are not Python's**: `pop` and `popleft` of an empty `deque` speak of a list, and
  `sum([]) / 0` of a float; the kind of the exception is right.
- **A field of a field** in heap mode (`t.b.items.append(2)`, `b.rows[0].append(5)`): only a name before the field is
  followed, and Lean refuses the text.
- **Effects at the top of a module**: a `print` outside of the main guard is a definition that `main` does not run, and
  an error raised there is lost (`docs/trust.md`).
- **`math.fmod`** is `x - y * trunc(x / y)` in floats, not the exact remainder that C gives.
- **A dict in value mode has no order.** It is a `Std.HashMap`: `for k in d`, `keys`, `values` and `items` come in
  another order than in Python, without a word. Heap mode uses `PyOrdDict`; see whether value mode can.
- **Heap mode, not translated**: `items`/`keys`/`values`/`update`/`copy`/`print`/truth of a dict, `**` in a dict
  literal, keys `True` and `1.0`, a list from `d.get`, `==` of nested lists, `pop` of a row, `+` and `+=` of lists,
  a comprehension of rows, a loop over a set, a generator or a `map` whose body may change a container.
- **Heap exceptions.** An explicit None function ending in raise has a Unit codomain on the
  effectful lambda path. Default binders, nested functions and other unresolved throw-only
  codomains still need coverage.

- **A boxed (`PyAny`) receiver with a concrete needle fails for `PyContains` only.** `2 in xs` where
  `xs` is boxed reports "failed to synthesize `PyContains PyAny ℤ`": the needle keeps its ascribed
  type, so no coercion fires, and `PyContains`'s `β` is an `outParam` (deliberately, to pin an
  otherwise-unconstrained argument), which rejects the generic `[PyToValue β]` instance that fixes
  `PyCount`/`PyFind`/`PyIndex`/`PyRemove` — "cannot find synthesization order".

- **`PastaBench/leetcode/LongestConsecutiveSequence` goldens are stale.** `s.remove(y)` now emits
  `pyRemove`, not `pySetRemove`; `Generated.lean` and `Proofs.lean` need regenerating (the instance
  reduces to `pySetRemove`, so the proofs should carry over under the rename).

- **A Python tuple is a Lean product, so three shapes diverge.** `(1,)` has no Lean counterpart
  and lowers to the bare element, so `print((1,))` prints `1`. `(a, b, c)` IS `(a, (b, c))`, so a
  boxed `(1, (2, 3))` is indistinguishable from `(1, 2, 3)` and prints as the latter; flat tuples
  win because they are far more common. `PyToValue`/`CoeHead` cover arities 2, 3 and 4, so a boxed
  5-tuple nests from the fifth element on. Fixing any of these means a real `PyTuple` runtime type
  rather than reusing `×`.

- **A MODULE-LEVEL empty container whose element stays un-inferred still goes stuck.** `out = []`
  followed only by `len(out)` / `print(out)` at module scope emits a bare `let out := []` and Lean
  reports "Failed to infer type of definition". The same shape inside a function now degrades to
  `List PyAny` (`anyFillLocals`, `TypeInfer/Solve/Stamp.lean`), but `stampNodeWith` deliberately
  writes only `_bench_ty` at module scope and inside the `__main__` guard, to keep value-mode output
  byte-identical, so no `_ty` reaches codegen there.

- **A class method that mutates a NON-`self` parameter loses the mutation.** `class S: def fill(self,
  xs): xs.append(1)` emits `let _ := S.fill s a`, so the caller's `a` stays `[]`.
  `annotate_threaded_params` (`driver.py`) builds its function table only from module-level
  `FunctionDef`s, so methods are never entered into it and their parameters are never threaded back.

- **Six libraries declare no `Behaviour` at all.** Every member of `re`, `random`, `operator`,
  `string`, `pandas` and `passta` infers as `.unknown`; `re.findall` → `list[str]` and `re.match` →
  `Optional[Match]` are the ones worth having. They are exempted wholesale in `noBehaviourAllowed`
  (`PALC/Libraries/TestBehaviourSync.lean`), which guards every other mapped member. `scipy.odeint`
  is the one straggler inside a covered library.

- **`random.shuffle` and `numpy.put` declare no `mutator`,** so codegen lowers the call to a
  discarded `let _ := …` and the mutation is lost (differential-verified for `shuffle`: Lean
  `[1,2,3,4,5]` vs CPython `[2,3,1,5,4]`). Listed in `knownMissingMutators`
  (`PALC/Libraries/TestBehaviourSync.lean`), whose guard fires once either is fixed. `random`'s
  members are `IO`, so the mutator has to thread the generator state as well as the list.

- **`popitem` has no rebuild runtime.** It is a declared mutator (`Libraries.builtinMutator?`), so
  every analysis threads it, but `statementMutatorRebuild?` has no `pyDictPopitem*` to rebuild with
  and lists it as an exception; `d.popitem()` fails to elaborate. Python pops the LAST inserted
  item, which `Std.HashMap` does not model, so the runtime needs a decision first.

- **A library mutator cannot declare that it GROWS its argument (value mode).** `bodyGrowsListVar`
  (`PyGens/UseCases/ControlFlow.lean`) gives `for x in q` the re-reading index-`while` lowering when
  the body grows `q`, reading `BuiltinMutator.grows`; `LibraryMutator` has no such field, so a BFS
  queue grown by `heapq.heappush` inside the loop still iterates a snapshot.

- **A generically-converted library needs an explicit lawfulness binder to carry a contract, and
  only `PyAny` has one.** `Generic.LawfulPyOrd` (`PyAPI/CommonProtocols/Sorting.lean`) is the three
  order facts a heap proof needs; the instance is proved for `PyAny` in
  `Libraries/heapq/proofs/Basic.lean`. There is deliberately no `[Ord α] → LawfulPyOrd α` default,
  because `Ord` carries no laws and the statement is false at a lawless instance (take `Ord Int`
  with `PyOrd.blt := fun _ _ => false`, or the 3-cycle on `Fin 3`, where `is_heap` is unsatisfiable
  on every permutation). The consequence is that a monomorphic heap (`list[int]`) cannot yet use the
  proved contracts: someone has to supply `LawfulPyOrd Int`, most likely as a low-priority instance
  derived from `Std.TransOrd`.
  TRAP, now guarded in `PALC/PyAPI/TestPyAny.lean`: `Ord PyAny` collapses INCOMPARABLE to `.eq`, so
  a low-priority `[Ord α] → PyLe α` default would make `1 ≤ "a"` true, silently removing the need
  for `Comparable` and making every heap theorem unfaithful to Python while still compiling. That is
  why `driver.py` BINDS `[PyLe αₚ]` in the generic preamble instead of letting it be derived.

- **A contracted function with no proof sidecar can HANG the build.** The generated placeholder is
  `mvcgen [...]` then `try taste?` then `all_goals sorry`, and on a large postcondition `taste?`'s
  `simp_all` does not come back — one `heapq` spec took 53 minutes before it was killed. Worse, the
  generated module is imported by `Libraries`, which `py2lean` needs, so the transpiler cannot be
  rebuilt to regenerate the file that is hanging it. `taste?` needs its own heartbeat budget.

- **`pastalean refute` cannot see a postcondition that does not mention `Result()`.**
  `src/refute/obligations.py:105-107` selects only `Ensures` clauses satisfying `_mentions_result`,
  so a void mutator's entire contract is invisible to counterexample search. That is exactly the
  shape a library like `heapq` needs, and refute would have caught `⦃True⦄ heapify x ⦃is_heap x⦄`
  being false in seconds.

- **`lake build PastaBench` is red on four goldens, and nothing routine runs it.** PastaBench is not
  a default lake target, so neither `lake build` nor PALC covers it. A full
  `.venv/bin/python PastaBench/pastabench.py regen` now writes 465/465 without degrading, but four
  of the regenerated modules do not elaborate, each from type inference in the working tree rather
  than from the contract pipeline: `ContinuousSubarrays` and
  `LongestContinuousSubarrayWithAbsoluteDiffLessThanOrEqualToLimit` now ascribe
  `sortedcontainers.pySortedListEmpty` as `PySet Int` while indexing it as a list;
  `CircularPermutationInBinaryRepresentation` gets `Array ℤ` where the ascription says `List ℤ`; and
  `MinimumTimeToCompleteTrips` renames a LOCAL named `time` to `time'rn`, which then resolves to
  `Type`. Then put PastaBench behind something that runs, or it will rot again.

- **`mvcgen` is deprecated syntax** (`use `vcgen` instead`, since 2026-08-21), and the whole
  `Std.Do` proof mode is deprecated in favour of `Std.WP` (2026-09-23). Our loop proofs and the
  generated preamble (`import Std.Tactic.Do` / `open Std.Do`) are on the old one; the deprecation is
  invisible because the proof files `set_option linter.all false`. Not yet worth migrating: in
  v4.37.0-rc2 `vcgen` has no in-tree *users* (the stdlib's own 25 `mvcgen` call sites each carry
  `set_option linter.deprecated.syntax false`), and `Std.WP` ships no replacement for the `⦃⌜P⌝⦄ prog
  ⦃⇓r => ⌜Q⌝⦄` triple our specs are written in — so we would be inventing the encoding ahead of
  upstream. `vcgen` does reuse the same `invariants ·` syntax, so the move should be mostly
  mechanical once the triple lands. Migrating may also be the only lever on `heapq`'s build cost:
  `mvcgen` on the generated `heapsort` takes ~22 s before the first case is reached (one internal
  `rfl` accounts for ~18 s of it), and that is independent of the simp set it is given — no
  `[-lemma]` erasure, and no change to the hand-written tactic script, moves it.

- **Mutating a container's elements through a loop variable** (`for ls in lists: ls.append(42)`) does
  not write back under value semantics (refute reports it as `FIDELITY_BUG`).
- **A list literal for an `Optional[list]` parameter** (`count([])` with `xs: Optional[List[int]]`):
  the `[]` coercion to `Option` gets stuck on the element type.
- **`getattr(obj, computed_name)`** is not translated (dispatch over the class's method names).

- **Callee parameter types do not flow back to callers** in TypeInfer: `def g(d): return f(d)` leaves
  `d` untyped even when `f`'s `d` is inferred `dict[str, int]` (refute works around it for its checkers
  with `refine_params`). Interproc only flows argument types into callee parameters.

- **Lambdas whose body raises** (`lambda: timedelta(days=10**9)`): the lambda is not lowered as an
  action, so calling it neither awaits nor propagates the exception.
- **User exception classes** (`class MyError(ValueError)`): the hierarchy table in `Core.lean`
  (`pyExcParent`) covers builtins and modelled libraries only.
- **Insertion-ordered dicts**: typed `dict[K, V]` is `Std.HashMap`, so iteration order differs from
  CPython; boxed (`PyAny`) dicts already keep insertion order.
- `x is not None` narrowing on attributes (`if self._tz is not None: self._tz.f()`) — only names are
  narrowed; the code has to bind a local first.

- **`pyPanic` errors are not catchable.** A runtime error raised from pure runtime code (`list.remove`
  on a missing element → `ValueError`, `set.remove` → `KeyError`, out-of-range indexing) is
  `pyPanic`: it records the kind in `pyErrorLog` so `pastalean refute` sees it, but it evaluates to
  `default`, so a surrounding `try`/`except` in the source does not fire and execution continues with
  a wrong value. Making these catchable means lifting the affected container methods into
  `PyExcept`, which changes the type of every caller.
