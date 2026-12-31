"""Imports above the functions (`src/imports.py`, `docs/strict-rules.md`): what is left out, what is refused, and what CPython says.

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
        assert all("no file beside" in x for x in info.get("supposed", [])) and bool(info.get("supposed")) == (above != "from __future__ import annotations\n")
        if bare:
            other, wanted = s.strict_candidate(bare.encode())
            assert result.lean_code == wanted.lean_code and info["certificate"] == other["certificate"] and "supposed" not in other, above
            assert info["source"] != other["source"] and info["span"][0] == other["span"][0] + above.count("\n")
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
    assert "SyntaxError" in in_python("import math\nfrom __future__ import annotations\n")
    assert "TypeError" in in_python("import math as len\n" + LEN + "f([1], 2)")
    assert "ImportError" in in_python("from math import sqroot\n" + F)


def test_transfers(s):
    programs = []
    for name in ("tide_marks", "rain_log"):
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
    print(f"ok {len(LEFT_OUT)} left out, {len(KEPT) + 1} refused, 2 transfers")
