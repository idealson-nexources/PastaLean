def bill(readings: list[int], bills: list[int], price: int) -> int:
    total = 0
    for i in range(len(bills)):
        used = readings[i + 1] - readings[i]
        if used < 0:
            break
        bills[i] = used * price
        total += bills[i]
    else:
        total += 1
    return total
