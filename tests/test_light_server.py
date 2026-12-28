"""The interpreted backend (`PASTALEAN_BACKEND=interpreted`): it never uses the native binary, and a
server that dies or cannot answer is an answer of the same backend or an error, never of the other one."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.api import Session
from src.backend import client as backend
from src.paths import REPO_ROOT

SOURCE = "def f(a: list[int], x: int) -> int:\n    a.append(x)\n    return len(a)\n"

# Every process that the client starts, to show what it runs.
started = []
popen, run = subprocess.Popen, subprocess.run


def spy(call):
    def wrapped(cmd, *args, **kw):
        started.append([str(c) for c in cmd])
        return call(cmd, *args, **kw)
    return wrapped


class Popen(popen):
    def __init__(self, cmd, *args, **kw):
        started.append([str(c) for c in cmd])
        super().__init__(cmd, *args, **kw)


subprocess.Popen, subprocess.run = Popen, spy(run)

with Session(mode="run", best_effort=False, repo_root=REPO_ROOT, backend="interpreted") as session:
    first = session.translate(SOURCE, heap=True)
    assert first.ok and not first.degraded, first.error
    server = next(o for o in vars(session).values() if isinstance(o, backend.LeanBackendClient))
    # The server dies between two requests: the next answer is the same, from the same backend.
    server.proc.kill()
    server.proc.wait()
    second = session.translate(SOURCE, heap=True)
    assert second.ok and second.lean_code == first.lean_code, second.error
    files = server.provenance_files()
    assert all(Path(f).is_file() for f in files) and not any(Path(f).name == "py2lean" for f in files), files

    # It dies, and no other can start: an error that says so.
    server.close()
    command = server._command
    server._command = lambda: [sys.executable, "-c", "raise SystemExit('no server')"]
    try:
        lost = session.translate(SOURCE, heap=True)
        assert not lost.ok and "no server" in str(lost.error), lost
    except backend.BackendError as e:
        assert "no server" in str(e), e
    server._command = command

native = [c for c in started if any(Path(a).name == "py2lean" for a in c) or c[1:2] == ["exe"]]
assert started and not native, native

# Libraries that are not there: refused before a server starts, and nothing is built.
with tempfile.TemporaryDirectory() as empty:
    (Path(empty) / "lakefile.toml").write_text('name = "empty"\n')
    (Path(empty) / "lean-toolchain").write_text((REPO_ROOT / "lean-toolchain").read_text())
    before = len(started)
    try:
        backend.LeanBackendClient(Path(empty), backend="interpreted").start()
    except backend.BackendError as e:
        assert "lake build" in str(e), e
    else:
        raise AssertionError("a server without its libraries")
    assert all("--no-build" in c for c in started[before:]), started[before:]

# A name that is not one of the two is refused, and not read as the default.
os.environ["PASTALEAN_BACKEND"] = "light"
try:
    backend.backend_mode(None)
except (ValueError, backend.BackendError):
    pass
else:
    raise AssertionError("unknown backend accepted")
print("light server passed")
