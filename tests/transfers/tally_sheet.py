"""What a file says of itself, and what its functions say.

The text has more than one line."""


def tally(sheet: list[int], point: int) -> int:
    """Counts the points, and writes one."""
    sheet.append(point)
    total = 0
    for p in sheet:
        total += p
    return total
