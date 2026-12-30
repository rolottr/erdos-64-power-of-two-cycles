"""Finite probes only. Generate rooted almost cubic graphs in discovery order."""
import json
import sys


def need(ok, msg):
    if not ok:
        print("VIOLATION:", msg)
        raise SystemExit(10)


def forbidden(adj, a, b, limit):
    def visit(x, seen, length):
        if x == b:
            return length >= 4 and length & (length - 1) == 0
        if length == limit:
            return False
        for y in adj[x]:
            if y not in seen and visit(y, seen | {y}, length + 1):
                return True
        return False

    return visit(a, {a}, 1)


def leaves(n, limit):
    adj = [[] for _ in range(n)]

    def grow(i, size, low):
        while i < size and len(adj[i]) == 3 - (i == 0):
            i += 1
            low = i + 1
        if i == size:
            if size == n:
                yield [row[:] for row in adj]
            return
        for j in range(low, min(size + 1, n)):
            if len(adj[j]) == 3 or (j < size and forbidden(adj, i, j, limit)):
                continue
            adj[i].append(j)
            adj[j].append(i)
            yield from grow(i, max(j + 1, size), j + 1)
            adj[i].pop()
            adj[j].pop()

    yield from grow(0, 1, 1)


def check_leaf(n, limit):
    witness = next(leaves(n, limit), None)
    need(witness is None, f"leaf order {n}, cutoff {limit}: {witness}")


H7 = [(0, 5), (0, 6), (1, 3), (1, 5), (2, 4), (2, 6), (3, 4), (3, 5), (4, 6)]
H8 = [(0, 4), (0, 7), (1, 6), (1, 7), (2, 3), (2, 5), (3, 5), (3, 7),
      (4, 5), (4, 6), (5, 6)]
H15 = H7 + [(a + 7, b + 7) for a, b in H7] + [(1, 8), (2, 14), (9, 14)]
BLOCKS = [(H7, (0, 1, 2)), (H8, (0, 1, 2)), (H15, (14, 0, 7))]


def paths(adj, a, b):
    # The number of vertices is the length including one external connector.
    def walk(p):
        if p[-1] == b:
            yield p
        else:
            for v in adj[p[-1]]:
                if v not in p:
                    yield from walk(p + [v])
    return {len(p): p for p in walk([a])}


def windows(edges, ports):
    adj = [[] for _ in range(max(max(x) for x in edges) + 1)]
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    spectra = {}
    for i, x in enumerate(ports):
        for j, y in enumerate(ports):
            if i != j:
                spec = paths(adj, x, y)
                need(spec and set(spec) == set(range(min(spec), max(spec) + 1)),
                     f"gap at {i},{j}")
                spectra[i, j] = spec
    return spectra


def check_turns(edges, ports):
    tab = windows(edges, ports)
    for i in range(3):
        slack = [max(p) - 2 * min(p) for (a, b), p in tab.items() if a == i]
        need(min(slack) >= -1 and max(slack) >= 0, f"turns at {i}: {slack}")
    return [[min(p), max(p)] for (i, j), p in tab.items() if i < j]


def check_sum(turns):
    sums = {0}
    for lo, hi in turns:
        sums = {a + b for a in sums for b in range(lo, hi + 1)}
    need(any(n >= 4 and n & (n - 1) == 0 for n in sums), f"miss {min(sums)}..{max(sums)}")


def covers():
    from collections import Counter
    counts = Counter()
    witnesses = []
    for p in [11, 13, 17, 19, 23, 29, 31, 37]:
        for a in range(2, p):
            # Tree edges 01, 02, 03 act by identity. Chords carry affine permutations.
            adj = [[] for _ in range(4 * p)]
            for i, j, m, c in [(0, 1, 1, 0), (0, 2, 1, 0), (0, 3, 1, 0),
                               (1, 2, -1, 0), (1, 3, -1, 1), (2, 3, -1, a)]:
                for t in range(p):
                    x, y = i * p + t, j * p + (m * t + c) % p
                    adj[x].append(y)
                    adj[y].append(x)
            need(all(len(set(row)) == 3 for row in adj), "degree")
            def seek(path, k):
                if len(path) == k:
                    return path if path[0] in adj[path[-1]] else None
                for v in adj[path[-1]]:
                    if v > path[0] and v not in path:
                        ans = seek(path + [v], k)
                        if ans:
                            return ans
            for k in (4, 8, 16, 32, 64, 128):
                cycle = next((z for i in range(4 * p) if (z := seek([i], k))), None)
                if cycle:
                    break
            need(cycle and len(set(cycle)) == k and all(
                v in adj[cycle[i-1]] for i, v in enumerate(cycle)), f"inspect {p},{a}")
            counts[k] += 1
            witnesses.append([p, a, cycle])
    return dict(counts), witnesses


def self_test():
    for check, args in [(check_leaf, (5, 3)), (check_sum, ([(4, 7)] * 9,)),
                        (check_turns, (H7[:-1], (0, 1, 2)))]:
        try:
            check(*args)
        except SystemExit as exc:
            if exc.code != 10:
                raise
        else:
            raise SystemExit("missed planted fault")
    check_leaf(5, 4)
    check_sum([(4, 7)] + [(3, 7)] * 8)
    check_turns(*BLOCKS[0])
    print("CONTROL_OK")


def main():
    if "--self-test" in sys.argv:
        self_test()
        return
    if "--plant" in sys.argv:
        check_leaf(5, 3)
    limit = 16
    max_order = 15
    for n in range(5, max_order + 1, 2):
        check_leaf(n, limit)
    tables = [check_turns(*block) for block in BLOCKS]
    for m in range(3, 9):
        check_sum([(4, 7)] * m)
    for m in (3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65):
        for strong in [p for tab in tables for p in tab if p[1] >= 2 * p[0]]:
            check_sum([(4, 7)] + [strong] * (m - 1))
    counts, witnesses = covers()
    need(counts == {8: 24, 16: 140}, "unexpected cover counts")
    need(tables == [[[3, 7], [3, 7], [4, 7]], [[3, 8], [4, 8], [4, 8]],
                    [[4, 15], [4, 15], [6, 15]]], "unexpected spectra")
    constants = {"max_order": max_order, "limit": limit, "covers": len(witnesses)}
    print(json.dumps({"constants": constants, "hits": 0, "spectra": tables,
                      "cycle_counts": counts, "cycles": witnesses}, sort_keys=True))


if __name__ == "__main__":
    main()
