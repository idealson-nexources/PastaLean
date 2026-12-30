def enter(log: list[int], plate: int, fee: int) -> int:
    log.append(plate)
    log.append(fee)
    return fee * 2


def arrive(log: list[int], queue: list[int], fees: dict[str, int], zone: str) -> int:
    return enter(log, queue.pop(), fees[zone])
