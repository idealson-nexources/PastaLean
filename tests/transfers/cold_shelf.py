from typing import List, Optional


def restack(crates: List[int], cold: int) -> List[int]:
    kept: List[int] = []
    for crate in crates:
        if crate < cold:
            kept.append(crate)
        else:
            kept.append(cold)
    crates.append(cold)
    return kept
