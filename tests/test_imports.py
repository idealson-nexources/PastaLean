"""What stands above the functions (`src/imports.py`, `docs/strict-rules.md`): what is left out, what is refused, and what CPython says.

`transfers/tide_marks.py` and `transfers/cold_shelf.py` were chosen before the rule, `transfers/rain_log.py` after it (`docs/transfers.md`). `CPYTHON` is the interpreter that they are compared with."""
import ast
import os
import subprocess
import sys

from pastalean import Session
from pastalean.diagnose import diagnose
from pastalean.imports import MODULES
from pastalean.split import split
from test_strict_blocks import transfer
from test_strict_calls import compared

F = "def f(xs: list[int], n: int) -> int:\n    xs.append(n)\n    return xs[0]\n"
LEN = "def f(xs: list[int], n: int) -> int:\n    xs.append(n)\n    return len(xs)\n"
# The import, the function, and the function without the import.
LEFT_OUT = [
    ("import math\n", F, F),
    ("import math, sys\nimport re as r  # é\n\n\n", F, F),
    ("from __future__ import annotations\nfrom typing import (\n    List,\n    Optional as Maybe,\n)\n", F.replace("list[", "List["), F),
    ("from typing import List as L\r\n", F.replace("list[", "L["), F),
    ("import typing as t\n", F.replace("list[", "t.List["), F),
    ("from collections import deque\n", "def f(xs: list[int], n: int) -> int:\n    dequeue = n\n    xs.append(dequeue)\n    return xs[0]\n", None),
    ("from typing import List\n", "def g(xs: List[int]) -> int:\n    return len(xs)\n\ndef f(xs: List[int], n: int) -> int:\n    xs.append(n)\n    return g(xs)\n", None),
]
G = "def g(xs: list[int]) -> int:\n    return len(xs)\n\ndef f(xs: list[int], n: int) -> int:\n    xs.append(n)\n    return g(xs)\n"
# The same with a name for a type, or a text that stands alone.
LEFT_OUT += [
    ("Row = list[int]\n", F.replace("list[int]", "Row"), F),
    ("type Row = list[int]\ntype Count = int\n", F.replace("list[int]", "Row").replace(": int", ": Count").replace("-> int", "-> Count"), F),
    ("Count = int\nRow = list[Count]\nGrid = list[Row]\n", "def f(r: Grid, n: Count) -> Count:\n    r[0].append(n)\n    return len(r[1])\n",
     "def f(r: list[list[int]], n: int) -> int:\n    r[0].append(n)\n    return len(r[1])\n"),
    ("from typing import List as L, TypeAlias\nRow: TypeAlias = L[int]\n", F.replace("list[int]", "Row"), F),
    ("import typing as t\nRow: t.TypeAlias = t.List[int]\nimport math\n", F.replace("list[int]", "Row"), F),
    ("Row = list[int]\nUnused = bool\n", G.replace("list[int]", "Row"), G),
    ("Count = int\n", F.replace("    return", "    m: Count = n\n    return"), F.replace("    return", "    m: int = n\n    return")),
    ('"""What the file is.\n\nMore."""\n', F, F),
    ("'é' ' two parts'\nfrom __future__ import annotations\n", F, F),
    ("", F.replace("    xs", '    """What `f` does."""\n    xs', 1), F),
    ('"file"\nRow = list[int]\n', G.replace("    ", '    "function"\n    ', 1).replace("list[int]", "Row"), G.replace("    ", "\n    ", 1)),
]
# What is refused: the label, the text, and a part of the detail.
KEPT = [
    ("nobody knows it", "import os\n" + F, "`os`"),
    ("a file of the program", "import helper\n" + F, "`helper`"),
    ("a part of a module", "import collections.abc\n" + F, "`collections.abc`"),
    ("beside this file", "from .math import pi\n" + F, "`.math`"),
    ("everything", "from math import *\n" + F, "`*`"),
    ("a name that is not there: it raises", "from math import sqroot\n" + F, "`sqroot`"),
    ("one that is known and one that is not", "import math\nimport os\n" + F, "`os`"),
    ("`len` is another one", "import math as len\n" + LEN, "`len`"),
    ("`len` is another one, that nothing uses", "import math as len\n" + F, "`len`"),
    ("`list` is another one", "from typing import List as list\n" + F, "`list`"),
    ("`__builtins__`", "import math as __builtins__\n" + LEN, "`__builtins__`"),
    ("used in the body", "import math\n" + F.replace("xs[0]", "math.floor(n)"), "`math` is imported, and used"),
    ("used in the body by its name", "from math import floor\n" + F.replace("xs[0]", "floor(n)"), "`floor` is imported, and used"),
    ("`List` in the body", "from typing import List\n" + F.replace("xs[0]", "List"), "`List` is imported, and used"),
    ("a type that is not read", "from typing import Optional\n" + F.replace("n: int", "n: Optional[int]"), "`Optional` is imported, and used"),
    ("a parameter with its name", "import math\n" + F.replace("n: int", "math: int").replace("(n)", "(math)"), "`math` is imported, and used"),
    ("the function with its name", "import math\n" + F.replace("def f", "def math"), "`math` is imported, and used"),
    ("a local with its name", "import math\n" + F.replace("    return", "    math = n\n    return"), "`math` is imported, and used"),
    ("twice the same name", "from typing import List\nimport math as List\n" + F.replace("list[", "List["), "`List`"),
    ("a file that CPython does not compile", "import math\nfrom __future__ import annotations\n" + F, "after another import"),
    ("a statement behind it", "import math; print(1)\n" + F, "on the line of an import"),
    ("two on one line", "import math; import re\n" + F, "on the line of an import"),
    ("behind the function", F + "import math\n", ""),
    ("a statement between them", "import math\nx = 1\nimport re\n" + F, ""),
    ("a name for a type, in the body", "Row = list[int]\n" + F.replace("list[int]", "Row").replace("return xs[0]", "return len(Row(xs))"), "`Row` is the name of a type, and used"),
    ("a parameter with its name", "n = int\n" + F, "`n` is the name of a type, and used"),
    ("the function with its name", "f = int\n" + F, "`f` is the name of a type, and used"),
    ("a name that has another meaning", "len = int\n" + LEN, "`len` has another meaning"),
    ("a name of Python for a type", "int = bool\n" + F, "`int` has another meaning"),
    ("a name given twice", "Row = int\nRow = list[int]\n" + F.replace("list[int]", "Row"), "`Row` has another meaning"),
    ("a type that a module says too", "import math as Row\nRow = list[int]\n" + F.replace("list[int]", "Row"), "`Row` has another meaning"),
    ("the flag behind a name", "Row = list[int]\nfrom __future__ import annotations\n" + F, "after another import"),
    ("a name for no type of the rules", "Row = list[str]\n" + F.replace("list[int]", "Row"), ""),
    ("a name before the one it is made of", "Row = list[Count]\nCount = int\n" + F.replace("list[int]", "Row"), ""),
    ("a type made of itself", "type Row = list[Row]\n" + F.replace("list[int]", "Row"), ""),
    ("a type with a parameter", "type Row[T] = list[T]\n" + F.replace("list[int]", "Row[int]"), ""),
    ("two names at once", "Row = Line = list[int]\n" + F.replace("list[int]", "Row"), ""),
    ("a list, not its type", "Row = [int]\n" + F.replace("list[int]", "Row"), ""),
    ("a call", "Row = type([])\n" + F.replace("list[int]", "Row"), ""),
    ("a name behind the function", F + "Row = list[int]\n", ""),
    ("a text that is computed", 'f"{print(1)}"\n' + F, ""),
    ("a second text", '"one"\n"two"\n' + F, ""),
    ("a text of bytes", 'b"one"\n' + F, ""),
    ("a text behind it, on the same line", '"one"; print(1)\n' + F, "on the line of an import"),
    ("a text that is no first statement", F.replace("    return", '    "text"\n    return'), ""),
    ("a text of a function that is computed", F.replace("    xs", '    f"{n}"\n    xs', 1), ""),
    *((f"`{n}`, that no rule reads", f"from typing import {n}\nimport typing\n" + F.replace("n: int", f"n: {n}{of}"), why) for n, of, why in (
        ("Optional", "[int]", "of another type, or `None`"), ("Union", "[int, bool]", "of another type, or `None`"), ("Any", "", "does not say which"),
        ("Sequence", "[int]", "of other classes"), ("Iterable", "[int]", "of other classes"), ("Dict", "[int, int]", "no rule reads"), ("Tuple", "[int, int]", "no rule reads"))),
    ("the same by the module", "import typing as t\n" + F.replace("n: int", "n: t.Optional[int]"), "`t.Optional` is imported, and used in a type"),
    *((f"a decorator: {d}", f"import functools, typing\n{d}\n" + F, "`") for d in ("@functools.cache", "@functools.lru_cache(None)", "@typing.final", "@typing.no_type_check")),
    *((f"a decorator: {d}", f"{d}\n" + F, "") for d in ("@staticmethod", "@property", "@(lambda f: f)")),
    ("in the function", F.replace("    xs", "    import math\n    xs", 1), ""),
    ("no function", "import math\n", ""),
]


def in_python(text):
    ran = subprocess.run([os.environ.get("CPYTHON", "python3"), "-c", text], capture_output=True, text=True)
    return ran.stdout + ran.stderr


def test_closed_list():
    """Every name is there in CPython, and each import prints nothing and binds that name alone."""
    text = "import builtins\nbefore = {*vars(builtins)}\n"
    for m, names in MODULES.items():
        text += f"import {m}\n" + "".join(f"from {m} import {n} as x\n" for n in sorted(names)) if m != "__future__" else ""
    assert in_python("from __future__ import annotations\n" + text + "assert {*vars(builtins)} == before\nprint('here')") == "here\n"


def test_left_out(s):
    for above, fn, bare in LEFT_OUT:
        info, result = s.strict_candidate((above + fn).encode())
        assert result is not None, (above, info)
        modules = [a.name if isinstance(n, ast.Import) else n.module for n in ast.parse(above).body if isinstance(n, (ast.Import, ast.ImportFrom)) for a in n.names]
        assert all("no file beside" in x for x in info.get("supposed", [])) and bool(info.get("supposed")) == bool({*modules} - {"__future__"})
        if bare:
            other, wanted = s.strict_candidate(("\n" * above.count("\n") + bare).encode())
            assert result.lean_code == wanted.lean_code and info["certificate"] == other["certificate"] and "supposed" not in other, above
            assert info["source"] != other["source"] and info["span"][0] == other["span"][0]
            assert in_python(above + fn) == "", above
        told, _ = s.strict_candidate((above + fn).encode(), beside=["helper"])
        assert told["status"] == "candidate" and "supposed" not in told
        assert "import" not in {x["code"] for x in diagnose(above + fn)["module"]}, above


def test_kept(s):
    for label, text, detail in KEPT:
        ast.parse(text)
        info, result = s.strict_candidate(text.encode())
        assert result is None and detail in info.get("detail", ""), (label, info)
    for beside in (["math"], ["other", "math"]):      # a file beside takes the place of the module
        info, result = s.strict_candidate(("import math\n" + F).encode(), beside=beside)
        assert result is None and "a file beside" in info["detail"]
    assert "import" in {x["code"] for x in diagnose("import math as len\n" + F)["module"]}
    # What these refusals avoid.
    assert "NameError" in in_python("Row = list[Count]\nCount = int\n")
    assert in_python('f"{print(1)}"\n') == "1\n"
    # A decorator changes the function that is called: `cache` gives the answer for `(1, 2)` when it is asked for `(True, 2)`, and raises for a list.
    assert "(1, 1) (1, True)" in in_python("import functools\ng = lambda n, m: n\nf = functools.cache(g)\nprint((f(1, 2), f(True, 2)), (g(1, 2), g(True, 2)))")
    assert "unhashable" in in_python("import functools\n@functools.cache\n" + F + "f([1], 2)")
    assert "SyntaxError" in in_python("import math\nfrom __future__ import annotations\n")
    assert "TypeError" in in_python("import math as len\n" + LEN + "f([1], 2)")
    assert "ImportError" in in_python("from math import sqroot\n" + F)


def test_transfers(s):
    programs = []
    for name in ("tide_marks", "rain_log", "tide_table", "stamp_book", "tally_sheet", "night_shift"):
        source, calls = transfer(name)
        info, result = s.strict_candidate(source.encode())
        assert result is not None, (name, info)
        programs.append((source, result.lean_code, calls))
    assert compared(programs) > 0
    # Refused for what it does, and as well without the import.
    source, _ = transfer("cold_shelf")
    bare = source.split("\n", 3)[3].replace("List[", "list[")
    for text in (source, bare):
        info, result = s.strict_candidate(text.encode())
        assert result is None and info["reason"] == "local-list-escapes"


def test_split(s):
    """The interpreter runs the import; what is translated has no name of it, but `List` in a type."""
    text = "{}def g(xs: {}[int]) -> int:\n    return len(xs)\n\ndef f(xs, d, k):\n    d.put(k)\n    return g(xs)\n"
    wanted = split(s, text.format("", "list").encode(), "f")
    for above, word in (("import math\n", "list"), ("from typing import List\n", "List"), ("import os\n", "list")):
        info, code = split(s, text.format(above, word).encode(), "f")
        assert info["status"] == "split" and code == wanted[1], (above, info)
    for above, word in (("from os import List\n", "List"), ("import math as g\n", "list")):
        info, code = split(s, text.format(above, word).encode(), "f")
        assert info["status"] == "refused" and code is None, above


if __name__ == "__main__":
    test_closed_list()
    with Session() as session:
        test_left_out(session)
        test_kept(session)
        test_transfers(session)
        test_split(session)
    print(f"ok {len(LEFT_OUT)} left out, {len(KEPT) + 1} refused, 7 transfers")
