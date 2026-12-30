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

## 2. Open: integers, `range`, calls, branches, item writes, `pop` (`Blocks.lean`)

See [strict-rules.md](strict-rules.md). The meaning is written on a state of the same type as the emitted one, the tuple of the integers that
change, with the number of the turn for a loop that asks for the item at each turn, and a `Bool` for `else` with `break`. So both
loops are equal turn by turn, with no word on the end and no fact on aliases.

A loop ends when it goes over `range(n)`, or over a list with a body that changes no list that was there before: only then may
the function call others and be called.

## 3. Left

- Calls for a loop that may not end: state `inner_arguments` for every number of turns (each turn made from a heap where the
  declared types hold gives such a heap again).
- A loop over `xs` whose body writes only to other lists, `for x in xs: ys.append(x)`: it ends when the two are not one list, which
  needs a fact on aliases. Item writes `xs[k] = e` in the body do not change the length, so the loop ends then too.
- `return` in a loop, `while`, `range(a, b)`.
