"""Where a float decides an integer, a branch or a text. The provable twin reads floats as rationals or reals, which
Python does not: there it may take another branch, or give another integer, and its theorems are not about Python.

An approximation from above, function by function: what a float only passes through is not named."""

_FLOAT_MEMBERS = {"sqrt", "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "log", "log2",
                  "log10", "log1p", "exp", "expm1", "pow", "fmod", "fabs", "hypot", "dist", "radians", "degrees",
                  "copysign", "pi", "e", "tau", "inf", "nan"}
_TO_INT = {"int", "round", "floor", "ceil", "trunc", "divmod"}
_TO_TEXT = {"str", "repr", "format"}
_TESTS = {"isnan", "isinf", "isfinite"}
_NOT_FLOAT = {"len", "range", "ord", "bool", "isinstance"}


def _holds_float(ann):
    if isinstance(ann, dict):
        return ann.get("id") == "float" or any(_holds_float(value) for value in ann.values())
    return isinstance(ann, list) and any(map(_holds_float, ann))


def _function(fn, float_functions):
    """What floats decide in the body of `fn`, in the order of the text."""
    args, names, found = fn.get("args") or {}, set(), []
    params = [arg for kind in ("posonlyargs", "args", "kwonlyargs") for arg in args.get(kind) or []]
    names.update(arg.get("arg") for arg in params if _holds_float(arg.get("annotation") or arg.get("_ty")))

    def is_float(node):
        if isinstance(node, list):
            return any([is_float(item) for item in node])
        if not isinstance(node, dict):
            return False
        kind = node.get("node_type")
        if kind == "Constant":
            return isinstance(node.get("value"), float)
        if kind == "Name":
            return node.get("id") in names or _holds_float(node.get("_ty"))
        if kind in ("Compare", "BoolOp", "FunctionDef", "ClassDef"):
            return kind == "BoolOp" and is_float(node.get("values"))
        if kind == "BinOp":
            return node.get("op") == "div" or is_float([node.get("left"), node.get("right")])
        if kind == "Call":
            func = node.get("func") or {}
            name = func.get("library_member") or func.get("id") or func.get("attr")
            if name == "float" or name in _FLOAT_MEMBERS and func.get("library_module") == "math" \
                    or name in float_functions:
                return True
            if name in _TO_INT | _TO_TEXT | _TESTS | _NOT_FLOAT and not (name == "round" and len(node["args"]) > 1):
                return False
            return is_float([node.get("args"), func.get("value")])
        if kind == "Attribute":
            return _holds_float(node.get("_ty")) or node.get("library_module") == "math" \
                and node.get("library_member") in _FLOAT_MEMBERS
        return is_float([value for key, value in node.items() if key not in ("annotation", "slice", "test")
                         and not key.startswith("_")])

    def bind(target):
        if isinstance(target, list):
            for part in target:
                bind(part)
        elif isinstance(target, dict):
            if target.get("node_type") == "Name":
                names.add(target.get("id"))
            else:
                bind([target.get("elts"), target.get("value")])

    def visit(node, note):
        if isinstance(node, list):
            for item in node:
                visit(item, note)
            return
        if not isinstance(node, dict):
            return
        kind = node.get("node_type")
        if kind in ("FunctionDef", "ClassDef") and node is not fn:
            return
        for source, targets in ((node.get("value"), [node.get("target"), node.get("targets")]),
                                (node.get("iter"), node.get("target"))):
            if source is not None and kind not in ("Subscript", "Attribute", "Return") and is_float(source):
                bind(targets)
        if kind == "Compare" and is_float([node.get("left"), node.get("right"), node.get("comparators")]):
            note("a comparison")
        elif kind in ("If", "While", "IfExp", "Assert") and is_float(node.get("test")):
            note("a branch")
        elif kind in ("BinOp", "AugAssign") and node.get("op") in ("floordiv", "mod") \
                and is_float([node.get("left"), node.get("right"), node.get("target"), node.get("value")]):
            note("//" if node["op"] == "floordiv" else "%")
        elif kind == "FormattedValue" and is_float(node.get("value")):
            note("a text")
        elif kind == "Call" and is_float(node.get("args")):
            func = node.get("func") or {}
            name = func.get("library_member") or func.get("id") or func.get("attr")
            if name in _TO_INT and not (name == "round" and len(node["args"]) > 1):
                note(name)
            elif name in _TO_TEXT:
                note("a text")
            elif name in _TESTS or name in ("sorted", "min", "max", "sort", "index", "count", "set", "any", "all"):
                note("a comparison")
        for key, value in node.items():
            if key not in ("annotation", "returns") and not key.startswith("_"):
                visit(value, note)

    # a name may be a float from a later line, in a loop
    before = -1
    while before != len(names):
        before = len(names)
        visit(fn.get("body"), lambda what: None)
    visit(fn.get("body"), lambda what: found.append(what) if what not in found else None)
    return found


def float_decides(module):
    """`["f: int", …]`: the functions of the annotated module where a float decides, and what."""
    functions, todo = [], [(module, "")]
    while todo:
        node, prefix = todo.pop()
        if isinstance(node, list):
            todo.extend((item, prefix) for item in reversed(node))
        elif isinstance(node, dict):
            if node.get("node_type") in ("FunctionDef", "ClassDef"):
                prefix += node.get("name", "")
                if node["node_type"] == "FunctionDef":
                    functions.append((prefix, node))
                prefix += "."
            todo.extend((value, prefix) for key, value in node.items() if not key.startswith("_"))
    float_functions = {fn["name"] for _, fn in functions if _holds_float(fn.get("returns") or fn.get("_ret_ty"))}
    marks = [(name, _function(fn, float_functions)) for name, fn in functions]
    return [f"{name}: {', '.join(found)}" for name, found in marks if found]
