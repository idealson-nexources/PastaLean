def raise_low(levels: list[int], floor: int) -> int:
    changed = 0
    at = 0
    for level in levels:
        at += 1
        if level >= floor:
            continue
        levels[at - 1] = floor
        changed += 1
    return changed
