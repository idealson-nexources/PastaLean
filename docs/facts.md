# Facts: who says the type of an argument

When a function calls another one of the same file, the called one is proved for arguments of the types that it declares.
An annotation of the called function says what it wishes; it does not make an argument an integer or a list. Each argument
of each inner call is therefore an **obligation**, and `strict_candidate` says who met it.

```python
info, result = session.strict_candidate(source, facts=None, types="rules", entry=None)
```

- `facts`: the list below, or `None`.
- `types="rules"`: an obligation without fact may be met by the rules themselves (`by: "rule"`).
- `types="facts"`: only verified facts count. The difference between the two modes measures what facts bring.
- `entry`: the function that is called from outside, when the file has several that no other one calls. Without it, each of these is one.

## Obligations

`info["obligations"]`, in the order of the reading:

| Field | Meaning |
|---|---|
| `id` | `caller@line:column/index` of the call: `twice@6:16/1` |
| `function`, `call` | the caller, and the span `[line, column, end line, end column]` of the call, as in `ast` |
| `callee`, `parameter`, `index`, `argument` | the called function, its parameter, its position, the span of the argument |
| `declared` | does the parameter have an annotation? |
| `conclusion` | `exact-int`, `live-int-list`, `live-list-of-int-lists` or, where the parameter is annotated, `exact-bool` or `live-list-of-bools`, of the value of the argument when the call is made; `null` when `declared` is false and no verified fact gives it |
| `by` | `fact`, `rule`, or `null` when nothing met it |
| `certificate` | with `by: "fact"`: the reference that the fact gave |

The certificate holds `[id, callee, parameter, conclusion, line, column]` for each, and the backend, which reads the
functions again from the IR, refuses a list that is not exactly its own.

`by: "rule"` means the check `typed` of `PastaLean/PyVerify/Strict/Calls.lean`, run by the backend on the functions that it
read, and the theorem `inner_arguments` proved on it: from an entry whose arguments are as declared, no inner call is ever
made with an argument of another type, on any heap, whatever is written before the call. A file of the fragment that is
admitted passes this check in both modes. So where every parameter has its annotation, a fact admits nothing that the rules
refuse; and where an argument is visibly of another type, the answer is a refusal whatever the facts say.

## Parameters without annotation

A function that is called in the file may have parameters without annotation. PastaLean does not look for their types: only
verified facts give them, and `types="rules"` alone refuses the file, with each place named. The fact on an argument then says
the type of the parameter.

| What is given | Answer |
|---|---|
| no fact for a call, or one that is only proposed | refused, `argument-type-unjustified`: `f@5:4/1: no type for v of note`, in both modes |
| two calls whose facts give two types to one parameter | refused, `argument-types-disagree`, with all the places |
| a verified fact whose conclusion is none of the three; two conclusions for one place | refused, `fact-refused` |
| a function that no call of the file reaches | refused, `argument-type-unjustified`: no call gives a type |
| a parameter of the entry without annotation, or its result | refused, `entry-type-missing`: these are hypotheses, and the text must say them |

A result without annotation is read from the first `return`, once the types of the parameters are known: `return e` gives the
type of `e`, a function without one gives `None`; every other `return` must agree. This needs no fact, also when all the parameters have annotations.

The source is not changed, and `source` is the digest of its bytes. The types are put in the syntax tree that is translated:
`info["given"]` has `{function, parameter, index, conclusion, type, obligations}` for each parameter, with the
places whose facts gave it, and `{function, type}` for each result. The IR in `info["trace"]["frontend"]` has these types as if
they were annotations. The emitted text is the one of the same file with the annotations written.

A false fact admits nothing wrong. The file is read again with these types, by the proposer and by the backend, and each
argument must have the type of its parameter by the rules: `note(xs, True)` with a fact that says `exact-int` is refused, for
`True` is no integer of the fragment. No fact of a file may say `exact-bool` or `live-list-of-bools`: a parameter that is a truth value, or a list of them, has its annotation. The facts bring what the text lacks; the theorems do not rest on them.

## The list of facts

```json
{"schema": 1,
 "facts": [
  {"obligation": "twice@6:16/1", "conclusion": "exact-int", "source": "<SHA-256 of the bytes of the source>",
   "status": "verified", "certificate": {"any": "reference to the proof"}}]}
```

| What is given | Answer |
|---|---|
| no fact for an obligation, `types="facts"` | refused, `argument-type-unjustified`; `detail` names each obligation that is not met |
| `status: "unverified"` | the same: what a type inference says alone is no fact |
| another `source`, another `conclusion`, an unknown `obligation`, another `status`, `verified` without `certificate`, another `schema`, a field that is not in the example above, in the list or in a fact | refused, `fact-refused`, in both modes |
| the same fact with another `certificate` | the same program; the reference is repeated in the answer |

PastaLean does not open the certificates: `verified` is the word of the caller, who must have checked the proof and
that it is about this `source` and this place. The answer repeats the reference so that it can be checked again.

The types of the arguments of the **entry** function are not obligations but facts to establish by its caller, as for one
function: `info["facts"]` ([strict-rules.md](strict-rules.md)).

Tests: `tests/test_strict_calls.py`, `facts`.
