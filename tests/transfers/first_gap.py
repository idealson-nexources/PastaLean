# The search ends the function from inside the loop; the list is marked before.
def first_gap(seats: list[int], width: int) -> int:
    free = 0
    for i in range(len(seats)):
        if seats[i] == 0:
            free += 1
            if free == width:
                seats[i] = -width
                return i - width + 1
        else:
            free = 0
    return -1
