"""Small labelled replay of the double with one bridge."""
from itertools import combinations
import json
import sys


def need(ok, msg):
    if not ok:
        print("VIOLATION:", msg)
        raise SystemExit(10)


def spectrum(adj):
    result = set()
    def visit(path):
        for v in adj[path[-1]]:
            if v == path[0] and len(path) >= 3:
                result.add(len(path))
            elif v > path[0] and v not in path:
                visit(path + [v])
    for u in range(len(adj)):
        visit([u])
    return result


def verify(n, edges, extra=False):
    base = [set() for _ in range(n)]
    for x, y in edges:
        base[x].add(y)
        base[y].add(x)
    both = [{v + offset for v in row} for offset in (0, n) for row in base]
    for v in range(1 + int(extra)):
        both[v].add(v + n)
        both[v+n].add(v)
    need(spectrum(both) == spectrum(base), f"extra cycle at {n} with {edges}")
    for i, row in enumerate(both):
        need(len(row) == len(base[i % n]) + (i % n == 0), f"degree at {i}")
    return min(map(len, both)) >= 3


def self_test():
    try:
        verify(2, [(0, 1)], extra=True)
    except SystemExit as exc:
        if exc.code != 10:
            raise
    else:
        raise SystemExit("missed square")
    verify(2, [(0, 1)])
    need(verify(5, [(0,1), (0,2), (1,3), (1,4), (2,3), (2,4), (3,4)]),
         "subdivision degree control")
    print("CONTROL_OK")


def main():
    if "--self-test" in sys.argv:
        self_test()
        return
    if "--plant" in sys.argv:
        verify(2, [(0, 1)], extra=True)
    checked = 0
    eligible = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for k, e in enumerate(pairs) if mask & (1 << k)]
            eligible += int(verify(n, edges))
            checked += 1
    need(checked == 1099, "domain size")
    need(eligible == 39, "eligible doubles")
    constants = {"graphs": checked, "eligible": eligible}
    print(json.dumps(constants, sort_keys=True))


if __name__ == "__main__":
    main()
