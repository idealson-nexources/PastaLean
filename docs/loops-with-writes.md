# Loops that write: what is open, and the plan

`Lists.lean` refuses a loop in a function that writes for its caller (`loop-in-heap-mode`). Two reasons, both in the text of
that file:

- `Block.run`, the meaning on the heap, reads the list of a loop once, before the first turn (`turnsRun`). In Python
  the list is asked for its next item at each turn, so `for x in xs: ys.append(x)` goes on over what it adds when `xs` and
  `ys` are one list. In value mode a loop body may not write the list that it goes through, and that is all it needs.
- the values of the lists live in the emitted state of the loop in value mode (`Array Int`), and in the heap in the other:
  the relation that `closeSteps` builds between the two states (`loop_same`) knows nothing of a heap.

The emitted text of `--heap` is right already: `iterStepM r size n` reads the list at the turn `n`, inside a
`repeat`. What is missing is a meaning for it in the rules, and the proof.

## 1. Open: a body of appends (`Calls.lean`)

`for i in xs:` or `for i in r[k]:`, with nothing but `ys.append(e)` in the body. No name changes in the loop, so the state is the
number of the turn alone and both sides are the same loop, step by step.

- Meaning: `turnsFrom`, the list read at each turn. `turns_next` and `turns_done` give each turn and the end;
  `turns_fixed`: when the body leaves the list as it is, each item has its turn, in order, and the loop ends.
- Certified: `f x₀ … = (table fns n).unit [x₀, …]` for all arguments, whether the lists are one or two. No fact
  on aliases is asked, since the meaning is right for both.
- `for x in xs: xs.append(x)` does not end, in Python as here. The logic says nothing of a loop without end: the theorem
  then says that both sides are the same loop, no more. So a function with a loop calls no function of its file and is
  called by none: `inner_arguments` would need the end of the loop.
- The target may not be a name already bound, and is not read after the loop, where Python may not have bound it.

Tried only when the rule for lists refuses a function for `loop-in-heap-mode` alone, or in a file of several
functions. Tests: `LOOPS` in `tests/test_strict_calls.py`; one wrong translation there stops at the length that the list
had before the first turn, and is refused.

## 2. Next: integers that change in the body

`n += 1` in the body makes the emitted state a tuple of the names that the body assigns, in the order of their `let mut`,
with the number of the turn; the meaning has an `Env`. Needed:

1. `Step.each` with a list of steps as its body (`set`, `push`), and `turnsFrom` over `Nat × Env`.
2. The two loops then have states of different types, and equality is lost when the loop does not end: `Lean.Loop` takes *some*
   solution of its equation, not the least one (`repeatM_eq`), so two loops without end cannot be compared. Either
   the loop ends, by `turns_fixed` (the list is made in the function and not written, or `range`), and a relation `R` kept by
   each turn gives related ends by induction; or the meaning is written on a state of the same type as the emitted one, the tuple
   of the names that change, and both loops are equal turn by turn as in 1, with no word on the end. The second needs
   no fact on aliases: try it first.
3. The names that the body assigns, slot by slot. `Lists.replaceLoop` already finds them for value mode.

## 3. Next: `range(n)`

The emitted loop is a `for` over `pyRange n`, a list that nobody can write: `List.forM`, no unrolling. The
meaning goes through the same list; `loop_same` by induction on the list. It ends, so calls inside of it may be allowed at once.

## 4. Then: calls and branches in a loop

- `inner_arguments` for a loop that may not end: either state it for every number of turns (each turn made from a heap where
  the declared types hold gives such a heap again: `Grows` already says it for one append), or admit the call only when
  `turns_fixed` applies: a list made in the function and never given away, or `range`.
- Branches: `ite` in `Step`, both sides split as `closeHeap` does in `Lists`.
- `pop`, `xs[k] = e` and `insert` in a loop come after their straight forms: `Grows` no longer holds of what they do to the lengths,
  though the types stay.
