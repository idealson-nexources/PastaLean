# `enumerate` with a number to begin with, and the item written back.
def seat_tax(seats: list[int], base: int) -> int:
    total = 0
    for row, price in enumerate(seats, base):
        seats[row - base] = price + row
        total += price * row
    else:
        seats.append(total)
    return total
