# Types written in a source, as texts

`pastalean.annotate` takes a module and its interface, a `.pyi`, and writes the types of the interface in the headers of the
module, **as texts, on the lines that are there**:

```python
def draw(jars, place):                                  # before
def draw(jars: "list[int]", place: "int") -> "int":     # after
```

```
python -m pastalean.annotate SOURCE.py INTERFACE.pyi --to ANOTHER.py --check 'COMMAND {folder} {source}'
python -m pastalean.annotate SOURCE.py INTERFACE.pyi --to ANOTHER.py --by-hand
```

It is optional: the interface says as much to a type checker without touching the source. What it gives to PastaLean: the
rules for a strict candidate ask for the types of the parameters, and read them in such a text ([strict-rules.md](strict-rules.md)).

- It writes another file, and never over one that is there. No line, import or other character is added.
- It asks for all or nothing: with one refusal, nothing is written. The answer, in JSON, gives every refusal and not the first alone.
- A function for which the interface has no type keeps its header, and its name is in `without`.
- Two passes are one.
- An interface may have a line `# source: SHA-256`. Then it has to come with its record, a JSON object with the SHA-256 of the interface (`interface`) and of the
  source (`source`): `NAME.interface.json` beside `NAME.pyi`, or `--record`. An interface that was changed since, or made for another text than this one (or this one without
  the annotations that the tool writes), is stale. An interface with neither line nor record, written by hand, is taken as it is: `recorded` in the answer is false.
  Who changes the interface and its record together is not found out by this: hence the next point.
- **Nothing is written before somebody answers for the interface.** `--check` gives the command by which its producer makes it again and compares it, byte by byte:
  it is run first, without a shell, with the folder of the interface for `{folder}` and the source for `{source}`, and has to end with 0; the files have to
  be the same before and after. `--by-hand` says that no tool made it, and is refused for an interface that has a record or names its source. With neither:
  `interface-unchecked`. The answer keeps which it was (`checked`: `again` or `by hand`). The command is taken at its word: one that always ends with 0 checks nothing. And whoever takes the
  record and the line away has an interface that is as if written by hand: `by hand` then stands in the answer.
- `from pastalean.annotate import annotate`; `annotate(source, interface, modules, record, checked)` with `bytes` gives the answer and the text or `None`.

## Why texts

`def` evaluates `list[int]`: it looks up `list` and `int` in the module and calls `list.__class_getitem__`. If the module has
another `list`, another program runs; if a name is not defined, the import raises. `from __future__ import annotations` changes a flag of
the code object of every function, and moves the lines. A text is a constant: nothing of the program runs, and
the code object of each function is the same, byte for byte.

## The domain

The module holds a docstring or none and `def`, each name once. A header is on one line, without decorator, with defaults
that are constants, and the body begins on a line after it. The types are made of `int`, `bool`, `str`, `object`, `None`, `list[...]` and `|`: their text is made from the
tree of the interface, so no quote, `\` or new line can come out. Python compiles the text without a warning: a warning shows the line.

A body has only what is on three lists (`FORMS`, `KNOWN`, `METHODS` in `src/annotate.py`): statements and expressions; its own names, as Python's own table of
symbols gives them, so that the variable of a comprehension is none of the function; the functions of the module, where it calls them; some built-in functions that read no annotation; the
methods of lists, dicts, sets and texts, where it calls them. All else is refused: any other attribute, `eval`, `getattr`, `format` and `format_map`, which read attributes that a
text names, `%` on a text, `with`, `lambda`. So a body has no way to the frame of a generator or of a traceback, nor to a function as a value.

What a parameter or a variable of a function is called does not matter: an annotation is read among the names of the module.

## What is refused

| `reason` | What it says | A `.pyi`? |
|---|---|---|
| `invalid-source` | it is not a text of Python 3.12 | no |
| `warning` | Python warns when it compiles the text, and shows the line | yes |
| `encoding` | it is not UTF-8, or it begins with a byte order mark | yes |
| `line-ends` | a line ends with `\r` alone | yes |
| `future-import` | `from __future__` changes the code of each function | yes |
| `import-with-effect` | what is imported does more, at its top, than define | yes |
| `import` | nobody has said what the import runs | yes |
| `class` | a class: there an annotation may make a field | yes |
| `statement` | the module does more than define functions | yes |
| `async` | a coroutine | yes |
| `type-parameters` | a function with type parameters | yes |
| `defined-twice` | the name is given twice | yes |
| `special-name` | Python gives this name of a module a meaning | yes |
| `decorator-reads-annotations` | the decorator reads the annotations: they would change what the name holds | others |
| `decorator` | nobody knows what the decorator reads | others |
| `default` | a default that is not a constant runs with the `def` | yes |
| `body-on-header` | the body begins on the line of the header: its columns would move | yes |
| `header-on-lines` | the header has several lines: a tracer would see the lines of the annotations | yes |
| `annotation-evaluated` | an annotation is there already, and `def` evaluates it | yes |
| `annotation-disagrees` | an annotation is there already, and the interface has another one | no |
| `parameters` | a parameter with `*`, or one that goes by name only | yes |
| `body-reads-annotations` | a body reads what the annotations change | yes |
| `body` | a body has a form or a name whose effect on the annotations is not known | yes |
| `invalid-interface` | the interface is not a text of Python 3.12 | no |
| `interface-stale` | the interface was made for another text, or was changed since, or has no record that says for which | no |
| `interface-unchecked` | nobody has made the interface again to compare it, and nobody says that it was written by hand | no |
| `interface-disagrees` | the interface has a function, or parameters, that the source has not | no |
| `interface-not-read` | the interface has more than imports and functions with all their types | yes |
| `import-needed` | the type needs an import, which would run in the source and not in the interface | yes |
| `name-rebound` | the module gives another meaning to a name of the type | yes |
| `name-unresolved` | nothing defines a name of the type | no |
| `type-not-read` | the type has a form that is not written | yes |

The last column says whether an interface beside the source is still justified, as far as this refusal goes: `yes`; `no`, since the interface is
wrong or for another text; `others`: not for this function, whose name holds what the decorator gave, but for the others of the module.
`import-with-effect` and `decorator-reads-annotations` give in `detail` the place, `noisy:1`. The command reads the files `*.py` beside the source for
that, and runs none of them. What they do not show is `import` or `decorator`: refused too.

`header-on-lines` is there because a tracer of the import (`sys.settrace`) sees a line for each annotation that stands on a line of its own.

## What the change does not alter, and what it does

`tests/test_annotate.py` checks it on CPython 3.12, for `modules/larder/shelf.py` and two programs of `PastaBench`, chosen before the tool, and for the small ones:
the tree without the annotations, with the places of everything in the bodies; the marshalled code of each function; the names of the module, what the import
prints, and its events for a tracer; the value or the exception of calls, with its text, lines and columns, and the lists that the caller keeps.

**It is no proof, and one client is supposed away**: a program that reads the annotations when it runs sees them: `f.__annotations__`, `inspect.signature`,
`typing.get_type_hints`, `help`, `functools.wraps`, `register` of `functools.singledispatch`, the source, the bytes of code of *the module*. Nothing
in the source of the module says that such a client exists, so nothing here can refuse it. Annotate only where the clients
import, call, and look at results, exceptions, lists and what is printed.

What the annotations say is what the interface says, neither more nor less: the tool does not check it.
