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
- `entry`: the function that is called from outside, when the file has several that no other one calls.

## Obligations

`info["obligations"]`, in the order of the reading:

| Field | Meaning |
|---|---|
| `id` | `caller@line:column/index` of the call: `twice@6:16/1` |
| `function`, `call` | the caller, and the span `[line, column, end line, end column]` of the call, as in `ast` |
| `callee`, `parameter`, `index`, `argument` | the called function, its parameter, its position, the span of the argument |
| `conclusion` | `exact-int`, `live-int-list` or `live-list-of-int-lists`, of the value of the argument when the call is made |
| `by` | `fact`, `rule`, or `null` when nothing met it |
| `certificate` | with `by: "fact"`: the reference that the fact gave |

The certificate holds `[id, callee, parameter, conclusion, line, column]` for each, and the backend, which reads the
functions again from the IR, refuses a list that is not exactly its own.

`by: "rule"` means the check `typed` of `PastaLean/PyVerify/Strict/Calls.lean`, run by the backend on the functions that it
read, and the theorem `inner_arguments` proved on it: from an entry whose arguments are as declared, no inner call is ever
made with an argument of another type, on any heap, whatever is written before the call. A file of the fragment that is
admitted passes this check in both modes. So a fact admits nothing that the rules refuse: where an argument is
visibly of another type, the answer is `argument-type-unjustified` whatever the facts say.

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
| another `source`, another `conclusion`, an unknown `obligation`, another `status`, `verified` without `certificate`, another `schema` | refused, `fact-refused`, in both modes |
| the same fact with another `certificate` | the same program; the reference is repeated in the answer |

PastaLean does not open the certificates: `verified` is the word of the caller, who must have checked the proof and
that it is about this `source` and this place. The answer repeats the reference so that it can be checked again.

The types of the arguments of the **entry** function are not obligations but facts to establish by its caller, as for one
function: `info["facts"]` ([strict-rules.md](strict-rules.md)).

Tests: `tests/test_strict_calls.py`, `facts`.
