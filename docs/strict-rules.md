# Strict candidates: admission by rules

`Session.strict_candidate(source)` admits a function when its certificate passes a checker written in Lean
and the emitted definition is proved to be the function that was read. No list of functions or digests is
consulted; the digests in the answer are there to trace a result back to its input.

1. `src/strict.py`, `propose`: reads CPython's syntax tree and proposes a certificate. It has the mode, the
   facts that the caller must establish (by position of the parameter), and the places read and written, in
   program order, and the body with the parameters numbered. It is not trusted.
2. `PastaLean/PyVerify/Strict/Task.lean`, task `certify`: reads the function again, from the IR, into `Fn`, or into
   `Flow` when it has branches, locals or loops.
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
comparisons, `//`, `%`, `while`, `break`, `range` with a start, lists together with branches or locals.

The proof about the emitted definition is searched at each translation: one normal form for both sides, then
for each loop a relation between the tuple and the slots, kept by one turn (`loop_same`) and so for every
length. A search that fails is a refusal; one that succeeds is checked by the kernel. The front end removes a
variable that is never read: such a function is refused, the IR being no longer the text that was read.

## What is proved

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
- the facts. `exact-int` and `live-int-list` say the exact built-in types: a subclass of `list` with its own
  `__len__` satisfies the annotation and not the fact. `builtin-len`, `builtin-ValueError` and
  `append-succeeds` (no memory error) have no counterpart in the theorems.
- `writes_sound` says of an element `rows[k]` that the cell is one that this place names in some heap, not
  in which one. `append_frame` gives the exact cell for one append.

Tests: `tests/test_strict.py` (without backend), `tests/test_strict_rules.py`.
