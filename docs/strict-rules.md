# Strict candidates: admission by rules

`Session.strict_candidate(source)` admits a function when its certificate passes a checker written in Lean
and the emitted definition is proved to be the function that was read. No list of functions or digests is
consulted; the digests in the answer are there to trace a result back to its input.

1. `src/strict.py`, `propose`: reads CPython's syntax tree and proposes a certificate. It has the mode, the
   facts that the caller must establish (by position of the parameter), and the places read and written, in
   program order, and the body with the parameters numbered. It is not trusted.
2. `PastaLean/PyVerify/Strict/Task.lean`, task `certify`: reads the function again, from the IR, into `Fn`.
   Variables become positions, so a renamed function is the same `Fn`. A function or parameter called `len`,
   `int`, `list` or `ValueError`, or two equal names, are refused.
3. `Rules.lean`, `check`: the certificate must have exactly the facts, reads and writes of the function, and
   value mode only without write and without exception. The body must be the one read in the IR. One fact too many is refused as well as one missing.
4. The emitted text is elaborated and the kernel checks
   `∀ x₀ …, f x₀ … = Fn.run fn [x₀, …]` (heap mode) or `… = Fn.value fn [x₀, …]` (value mode) for the
   definition `f` of that text, with no other axiom than `propext`, `Classical.choice`, `Quot.sound`.

What is proved once for every accepted certificate, in `Rules.lean`:

- `no_write_in_value`: value mode has no write and no exception.
- `value_sound`: with the declared types and lengths, and whatever the aliases, the function on the heap
  returns `Fn.value` of the contents and leaves the heap unchanged.
- `writes_sound`: a cell that changes, even in a function that raises, is named by a write of the certificate.
- `refusal_none` (`Task.lean`): the reasons given for a refusal cover exactly `check`.

What is not proved here:

- that the IR has the meaning of the Python source. The proposer and the backend read two different trees
  (CPython's, and the IR), and any difference in their two readings is refused; this is a comparison at each
  translation, not a theorem;
- that `Fn.run` is what CPython does: `readRef`, `modifyRef` and `listRefAt` are the runtime of `--heap`;
- the facts. `exact-int` and `live-int-list` say the exact built-in types: a subclass of `list` with its own
  `__len__` satisfies the annotation and not the fact. `builtin-len`, `builtin-ValueError` and
  `append-succeeds` (no memory error) have no counterpart in the theorems.
- `writes_sound` says of an element `rows[k]` that the cell is one that this place names in some heap, not
  in which one. `append_frame` gives the exact cell for one append.

Tests: `tests/test_strict.py` (without backend), `tests/test_strict_rules.py`.
