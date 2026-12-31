from typing import List, Optional


def settle(drops: List[int], floor: int) -> int:
    spilled = 0
    for i in range(len(drops)):
        if drops[i] < floor:
            spilled += floor - drops[i]
            drops[i] = floor
    drops.append(spilled)
    return spilled
