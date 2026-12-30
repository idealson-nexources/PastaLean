from quay import crossings

for wallet, loads, limit in ([50, 1], [2, 7, 4], 3), ([5], [1, 1, 1, 1], 0), ([], [], 1), ([9, 9, 9], [2], 5), ([10 ** 30], [10 ** 29, -4], 2):
    try:
        print(crossings(wallet, loads, limit), wallet, loads)
    except IndexError as e:
        print(type(e).__name__, wallet, loads)
