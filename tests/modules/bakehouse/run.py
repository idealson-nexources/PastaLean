from counter import morning

SAME = [1, 2]
for trays, orders in ([], [2, 5]), ([7], []), (SAME, SAME[:]):
    print(morning(trays, orders), trays, orders)
