"""The prescribed calls of `cases.json`, run by the interpreter that runs this file: the end of each call and its lists after it."""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
for case in json.loads((HERE / "cases.json").read_text())["cases"]:
    for call in case["calls"]:
        names = {}
        exec((HERE / case["file"]).read_text(), names)
        *before, last = call.split("; ")
        own = {}
        for line in before:
            exec(line, own)
        own.pop("__builtins__", None)
        try:
            end = repr(eval(last, {**names, **own}))
        except Exception as error:
            end = repr(error)
        print(case["file"], "|", call, "->", end, own)
