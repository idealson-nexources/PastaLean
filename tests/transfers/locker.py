def bump(uses: list[int], door: int) -> int:
    uses[door] += 1
    return uses[door]


def open_door(uses: list[int], door: int, limit: int) -> bool:
    return bump(uses, door) <= limit


def reset(uses: list[int]) -> int:
    seen = 0
    for i in range(len(uses)):
        seen += uses[i]
        uses[i] = 0
    return seen
