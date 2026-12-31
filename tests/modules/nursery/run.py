from rows import rounds

for pots, cans in ([0, 3, 1], 5), ([], 2), ([9], 1), ([-4, 0], 3):
    print(rounds(pots, cans), pots)
