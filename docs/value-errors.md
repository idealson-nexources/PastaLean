# What fails in Python, by value

Without `--heap` the emitted operations are total functions: `xs[9]`, `1 // 0`, `int("x")` have a default value.

**Outside of a `try`, value mode has no exceptions.** The program stops, with a failure: `run_program` sets
`LEAN_ABORT_ON_PANIC=1`, and Lean's runtime ends the process with status 134; what was printed before stays. The variable is the
runtime's, so it holds for `lean --run` and for a compiled program. Whoever starts the program in another way has to set it: without
it a line `PANIC` goes to the error stream, the program goes on with the default, and its status may be 0.

**The term that is proved keeps the default.** A proof in value mode says nothing of a call that would raise in Python.

**In a `try`, and in the functions that it calls**, the operations raise as Python's do (`PyAPI/Heap/Checked.lean`, stamped by
`annotate_failing_in_try`), so the handlers run. `del`, `pop`, `remove` and `xs[i] = v` have no such operation by value: there the
program is refused, with the line.

`pyRaiseOr msg v ok` (`PyAPI/PyPanic.lean`) is for an operation whose model keeps a value where Python raises, such as `a % 0`. It
*is* `v`, so no statement changes; its one `implemented_by` adds the panic at run time.

Tested against CPython: `tests/test_value_errors.py`, 36 operations. What still goes on without a word, outside of a `try`:
- `assert`: in value mode it is no statement of the program that runs;
- `a, b = xs` with a list that is too long (too short stops);
- an operation whose result is never used: Lean's compiler may drop it.
