"""Imports above the functions that change nothing of what these do: `docs/strict-rules.md`, "Imports".

Only modules of Python in a closed list, which define and do nothing else that can be seen, and only if no name that they bind is used,
but `List` of `typing` in an annotation, which is read as `list`. What is imported is not looked at: that it is the module of
Python, and not a file beside with its name, is supposed, unless the names of the files beside are given."""
import ast
import builtins

# A module -> the names that may be taken from it. All of them are there in CPython 3.12 (`tests/test_imports.py`): another one would raise.
MODULES = {
    "__future__": {"annotations"},
    "bisect": {"bisect", "bisect_left", "bisect_right", "insort", "insort_left", "insort_right"},
    "collections": {"ChainMap", "Counter", "OrderedDict", "defaultdict", "deque", "namedtuple"},
    "copy": {"copy", "deepcopy"},
    "functools": {"cache", "cmp_to_key", "lru_cache", "partial", "reduce", "total_ordering", "wraps"},
    "heapq": {"heapify", "heappop", "heappush", "heappushpop", "heapreplace", "merge", "nlargest", "nsmallest"},
    "itertools": {"accumulate", "chain", "combinations", "combinations_with_replacement", "count", "cycle", "dropwhile", "groupby",
                  "islice", "pairwise", "permutations", "product", "repeat", "starmap", "takewhile", "zip_longest"},
    "math": {"ceil", "comb", "cos", "e", "exp", "fabs", "factorial", "floor", "fmod", "gcd", "hypot", "inf", "isclose", "isinf", "isnan", "isqrt",
             "lcm", "log", "log10", "log2", "nan", "perm", "pi", "prod", "sin", "sqrt", "tan", "trunc"},
    "operator": {"add", "attrgetter", "itemgetter", "mul", "sub", "xor"},
    "re": {"findall", "fullmatch", "match", "search", "split"},
    "string": {"ascii_letters", "ascii_lowercase", "ascii_uppercase", "digits", "punctuation"},
    "sys": {"maxsize"},
    "typing": {"Any", "Callable", "DefaultDict", "Deque", "Dict", "FrozenSet", "Generic", "Iterable", "Iterator", "List", "Mapping", "NamedTuple",
               "Optional", "Sequence", "Set", "Tuple", "TypeVar", "Union"},
}


class Kept(Exception):
    """An import that is not left out, and why."""


def bound(node):
    """What an import binds: `(name here, module, name there or None)`."""
    if isinstance(node, ast.Import):
        found = [(a.asname or a.name, a.name, None) for a in node.names]
    else:
        found = [(a.asname or a.name, "." * node.level + (node.module or ""), a.name) for a in node.names]
    for _, module, name in found:
        if module not in MODULES or module == "__future__" and name is None:
            raise Kept(f"line {node.lineno}: nothing says what `{module}` runs")
        if name is not None and name not in MODULES[module]:
            raise Kept(f"line {node.lineno}: `{name}` of `{module}`")
    return found


def blanked(text, nodes):
    """The text with these statements blanked: every other character keeps its place."""
    lines = text.encode().splitlines(keepends=True)
    for n in nodes:
        for i in range(n.lineno - 1, n.end_lineno):
            line = lines[i]
            start = n.col_offset if i == n.lineno - 1 else 0
            end = n.end_col_offset if i == n.end_lineno - 1 else len(line.rstrip(b"\r\n"))
            lines[i] = line[:start] + b" " * (end - start) + line[end:]
    return b"".join(lines).decode()


class Lists(ast.NodeTransformer):
    """`List[...]` of `typing` becomes `list[...]`."""

    def __init__(self, names, modules):
        self.names, self.modules, self.found = names, modules, False

    def visit_Subscript(self, node):
        self.generic_visit(node)
        v = node.value
        if isinstance(v, ast.Name) and v.id in self.names or isinstance(v, ast.Attribute) and v.attr == "List" \
                and isinstance(v.value, ast.Name) and v.value.id in self.modules:
            node.value, self.found = ast.copy_location(ast.Name("list", ast.Load()), v), True
        return node


def without_imports(text, tree, beside=None):
    """The text and the tree without the imports above the functions, whether an annotation was changed, and what is supposed.
    `beside`: the names of the modules that stand where Python looks first, if they are known. Raises `Kept`."""
    nodes = []
    for n in tree.body:
        if not isinstance(n, (ast.Import, ast.ImportFrom)):
            break
        nodes.append(n)
    if not nodes:
        return text, tree, False, []
    names, lists, typing, first = [], set(), set(), True
    for n in nodes:
        future = isinstance(n, ast.ImportFrom) and n.module == "__future__"
        first = first and future
        if future and not first:
            raise Kept(f"line {n.lineno}: `__future__` after another import")
        for here, module, name in bound(n):
            if module in (beside or ()):
                raise Kept(f"line {n.lineno}: a file beside has the name of `{module}`")
            if here in names or here.startswith("__") or hasattr(builtins, here):
                raise Kept(f"line {n.lineno}: `{here}` has another meaning already")
            names.append(here)
            if (module, name) == ("typing", "List"):
                lists.add(here)
            elif (module, name) == ("typing", None):
                typing.add(here)
    whole = blanked(text, nodes)
    try:
        left = ast.parse(whole, feature_version=(3, 12))
    except SyntaxError:
        raise Kept(f"line {nodes[0].lineno}: a statement on the line of an import") from None
    if [ast.dump(n, include_attributes=True) for n in left.body] != [ast.dump(n, include_attributes=True) for n in tree.body[len(nodes):]]:
        raise Kept(f"line {nodes[0].lineno}: a statement on the line of an import")
    change = Lists(lists, typing)
    for n in ast.walk(left):
        for field in ("annotation", "returns"):
            if isinstance(note := getattr(n, field, None), ast.expr):
                setattr(n, field, change.visit(note))
    for n in ast.walk(left):
        name = getattr(n, "id", None) or getattr(n, "arg", None) or getattr(n, "name", None)
        if name in names:
            raise Kept(f"line {getattr(n, 'lineno', 1)}: `{name}` is imported, and used")
    taken = dict.fromkeys(m for n in nodes for _, m, _ in bound(n) if m != "__future__")
    return whole, left, change.found, [f"`{m}` is the module of Python: no file beside has its name" for m in taken] if beside is None else []
