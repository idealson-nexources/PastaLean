def serve(waiting: list[int], place: int) -> int:
    return waiting.pop(place)


def two_desks(waiting: list[int], served: list[int]) -> bool:
    first = serve(waiting, 0)
    second = serve(waiting, -1)
    served.append(first * 100 + second)
    return first < second
