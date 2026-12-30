def note(orders: list[int], table: int) -> int:
    orders.append(table)
    return len(orders)


def serve(orders: list[int], waiting: list[int], seats: dict[str, int], name: str) -> int:
    before = note(orders, seats[name])
    late = waiting.pop()
    return note(orders, late) - before
