def meter(readings: list[int], night: bool, cap: int) -> int:
    total = 0
    for i in range(len(readings)):
        if night and readings[i] > cap:
            readings[i] = cap
        if not night:
            total += 2 * readings[i]
        else:
            total += readings[i]
    return total
