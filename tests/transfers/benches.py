def seat(benches: list[list[int]], guest: int) -> list[list[int]]:
    for bench in benches:
        if len(bench) < 2:
            bench.append(guest)
            break
    else:
        benches[0][0] = guest
    return benches
