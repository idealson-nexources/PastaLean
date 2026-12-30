def rolls(out: list[int], seed: int, n: int) -> int:
    for i in range(n):
        seed ^= seed << 13
        seed ^= seed >> 7
        seed = (seed ^ seed << 17) & 18446744073709551615
        out.append(seed ** 2 % 6 + 1)
    return seed
