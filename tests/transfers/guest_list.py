def cross_out(guests: list[int], gone: list[int]) -> int:
    seen = 0
    for guest in guests:
        if guest < 0 or guest == gone[0]:
            guests.remove(guest)
        seen += 1
    return seen * 100 + len(guests)
