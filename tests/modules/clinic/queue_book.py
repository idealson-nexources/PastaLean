def room(waiting: list[int], limit: int) -> bool:
    return len(waiting) < limit


def enter(waiting: list[int], person: int) -> int:
    waiting.append(person)
    return len(waiting)


def leave(waiting: list[int]) -> int:
    return waiting.pop(0)
