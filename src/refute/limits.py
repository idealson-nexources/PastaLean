"""A per-process memory cap for everything PastaLean spawns (search harnesses, the Lean backend,
benchmark tools). The cap is the address-space limit, `PASTALEAN_MEM_GB` gigabytes (default 64; `0`
disables it): a runaway process gets a `MemoryError` instead of exhausting the machine. It bounds
*virtual* memory, which Lean reserves far beyond what it touches (mmapped `.olean`s, thread stacks):
at 32 GB a Mathlib-importing `lean` fails with "failed to create thread". A system may refuse the limit (macOS, where a
process has reserved more than that when it starts): the work goes on, with a warning, and the results say that no limit
holds (`memory_cap`).

Importable both as `pastalean.refute.limits` and, from the harness scripts, as a sibling `limits`.
"""

from __future__ import annotations

import functools
import logging
import os
import resource

DEFAULT_GB = 64


def cap_bytes() -> int | None:
    try:
        gb = float(os.environ.get("PASTALEAN_MEM_GB", DEFAULT_GB))
    except ValueError:
        gb = DEFAULT_GB
    return int(gb * 2 ** 30) if gb > 0 else None


def apply_memory_cap() -> int | None:
    """Cap this process (use directly, or as `preexec_fn` so it applies to a child). Gives the limit that holds then,
    None when the system refuses it."""
    cap = cap_bytes()
    if cap is None:
        return None
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    if hard != resource.RLIM_INFINITY:
        cap = min(cap, hard)
    if soft == resource.RLIM_INFINITY or soft > cap:
        try:
            resource.setrlimit(resource.RLIMIT_AS, (cap, hard))
        except (ValueError, OSError):
            return None
    else:
        cap = soft
    return cap


def memory_cap() -> int | None:
    """The limit, in bytes, of the processes that are started from here; None: no limit holds. Asked once for each
    value of `PASTALEAN_MEM_GB`, with a warning when the system refuses."""
    return _memory_cap(cap_bytes())


@functools.lru_cache(maxsize=None)
def _memory_cap(wanted: int | None) -> int | None:
    if wanted is None:
        return None
    # what a child will be told: the soft limit of this process is lowered, and put back at once
    before = resource.getrlimit(resource.RLIMIT_AS)
    cap = apply_memory_cap()
    if cap is None:
        logging.getLogger(__name__).warning(
            "the system refuses a memory limit of %.0f GB: Lean and the searches run without one", wanted / 2 ** 30)
    elif resource.getrlimit(resource.RLIMIT_AS) != before:
        resource.setrlimit(resource.RLIMIT_AS, before)
    return cap


def lean_env(base: dict[str, str] | None = None) -> dict[str, str]:
    """The environment (`base`, default ours) for a Lean process that evaluates programs: no panic
    backtraces, since every Python runtime error is a Lean panic and symbolising one costs ~70 ms."""
    return {**(os.environ if base is None else base), "LEAN_BACKTRACE": "0"}


def backend_preexec() -> None:
    """`preexec_fn` for a long-lived Lean server: the memory cap, and death with its parent (Linux), so a
    killed client does not leave the server spinning on an abandoned search."""
    apply_memory_cap()
    try:
        import ctypes
        import signal
        ctypes.CDLL("libc.so.6", use_errno=True).prctl(1, signal.SIGKILL)   # PR_SET_PDEATHSIG
    except (OSError, AttributeError):
        pass
