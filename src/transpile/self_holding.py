"""Lists and dicts that hold themselves. Under `--heap` each container has one type, and that of a list which is
among its own items has no end: Lean would refuse the text without a word on the cause."""
import ast

_CONTAINERS = (ast.List, ast.Dict, ast.Set, ast.ListComp, ast.DictComp, ast.SetComp)
_MAKERS = {"list", "dict", "set", "deque", "defaultdict"}
# Methods that put an argument in the receiver, with the position of this argument.
_PUTS = {"append": 0, "appendleft": 0, "add": 0, "insert": 1, "setdefault": 1}


def _scope(body):
    """The nodes of a function (or of the module), without those of the functions and classes inside."""
    todo = list(reversed(body))
    while todo:
        node = todo.pop()
        yield node
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
            todo.extend(reversed(list(ast.iter_child_nodes(node))))


def _makes(value):
    if isinstance(value, ast.BinOp):
        return _makes(value.left) or _makes(value.right)
    if isinstance(value, ast.Call):
        return isinstance(value.func, ast.Name) and value.func.id in _MAKERS
    return isinstance(value, _CONTAINERS)


def _held(value):
    """The names among the items of a new container, or the name itself."""
    if isinstance(value, ast.Name):
        return [value.id]
    if isinstance(value, ast.BinOp):
        return _held(value.left) + _held(value.right) if _makes(value) else []
    items = value.values if isinstance(value, ast.Dict) else getattr(value, "elts", [])
    return [name for item in items if item is not None for name in _held(item)]


def _root(node):
    while isinstance(node, ast.Subscript):
        node = node.value
    return node.id if isinstance(node, ast.Name) else None


def _in_scope(body, args):
    known, holds, puts = set(), {}, []
    for arg in args:
        ann = arg.annotation
        head = ann.value if isinstance(ann, ast.Subscript) else ann
        if isinstance(head, ast.Name) and head.id.lower() in _MAKERS:
            known.add(arg.arg)
    for node in _scope(body):
        targets = node.targets if isinstance(node, ast.Assign) else \
            [node.target] if isinstance(node, ast.AnnAssign) else []
        for target in targets:
            if node.value is None:
                continue
            if isinstance(target, ast.Name):
                # another name of the same list, or a new one with these items
                same = isinstance(node.value, ast.Name)
                if _makes(node.value):
                    known.add(target.id)
                for name in _held(node.value) if same or _makes(node.value) else []:
                    holds.setdefault(target.id, set()).add(name)
                    if same:
                        holds.setdefault(name, set()).add(target.id)
            elif isinstance(target, ast.Subscript) and not isinstance(target.slice, ast.Slice):
                puts.append((node, _root(target), node.value))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr in _PUTS:
            place = _PUTS[node.func.attr]
            if len(node.args) > place:
                puts.append((node, _root(node.func.value), node.args[place]))
    grew = True
    while grew:  # `b = a`: what is known of one is known of the other
        more = {a for a, items in holds.items() for b in items if b in known and a in holds.get(b, ())} - known
        grew = bool(more)
        known |= more
    for node, into, value in sorted(puts, key=lambda put: put[0].lineno):
        holds.setdefault(into, set()).update(_held(value))
        seen, todo = set(), [name for name in _held(value) if name in known]
        while todo:
            name = todo.pop()
            if name not in seen:
                seen.add(name)
                todo += [item for item in holds.get(name, ()) if item in known]
        if into in known and into in seen:
            return node.lineno, into
    return None


def self_holding(source):
    """The first line that puts a container in itself, directly or through others, with its name; None without one.
    Only what the names of one function show: not what a call, an attribute or an item does."""
    tree = ast.parse(source)
    scopes = [(tree.body, [])] + [
        (node.body, [*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs])
        for node in ast.walk(tree) if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))]
    return min(filter(None, (_in_scope(*scope) for scope in scopes)), default=None)
