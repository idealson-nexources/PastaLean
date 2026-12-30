def next_high(limits: list[int]) -> int:
    limits.append(limits[0])
    return limits.pop(0)


def calm(readings: list[int], limits: list[int], low: int) -> int:
    count = 0
    for i in range(3):
        if low < readings.pop() <= next_high(limits):
            count += 1
    return count
