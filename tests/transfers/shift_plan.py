def weekday(day: int, length: int) -> int:
    return day % length


def swap_shift(plan: list[int], day: int) -> int:
    here = weekday(day, len(plan))
    there = weekday(day + 1, len(plan))
    saved = plan[here]
    plan[here] = plan[there]
    plan[there] = saved
    return (day + 1) // len(plan)
