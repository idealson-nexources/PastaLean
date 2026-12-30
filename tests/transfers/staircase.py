def climbs(steps: list[int], limit: int) -> bool:
    rising = True
    last = 0
    for step in steps:
        if step <= last or step - last > limit:
            rising = False
        last = step
    return rising and last > 0
