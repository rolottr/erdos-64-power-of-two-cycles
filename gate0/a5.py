"""A cubic Cayley graph on A5 with first power-of-two cycle length 16."""
from collections import deque
import sys


def require(ok, msg):
    if not ok:
        print("VIOLATION:", msg)
        raise SystemExit(10)


def check_erdos_64_a5_nearmiss(expect_first_pow2=16):
    def comp(p, q):
        return tuple(p[q[i]] for i in range(5))

    def inv(p):
        r = [0] * 5
        for i, v in enumerate(p):
            r[v] = i
        return tuple(r)

    t = (1, 0, 3, 2, 4)   # (0 1)(2 3)
    a = (1, 2, 3, 4, 0)   # (0 1 2 3 4)
    ai = inv(a)
    e = (0, 1, 2, 3, 4)

    elems = [e]
    idx = {e: 0}
    q = deque([e])
    while q:
        g = q.popleft()
        for s in (t, a, ai):
            h = comp(g, s)
            if h not in idx:
                idx[h] = len(elems)
                elems.append(h)
                q.append(h)

    n = len(elems)
    require(n == 60, "expected |A_5|=60, got %d" % n)
    adj = [sorted(set(idx[comp(g, s)] for s in (t, a, ai))) for g in elems]
    for u in range(n):
        require(len(adj[u]) == 3, "vertex %d degree %d != 3" % (u, len(adj[u])))
        require(u not in adj[u], "self-loop at %d" % u)
        for v in adj[u]:
            require(u in adj[v], "asymmetric edge (%d,%d)" % (u, v))

    # Verify non-bipartite (explicit 5-cycle e, a, a^2, a^3, a^4)
    c5 = [idx[e]]
    cur = e
    for _ in range(4):
        cur = comp(cur, a)
        c5.append(idx[cur])
    require(len(set(c5)) == 5, "C_5 vertices not distinct")
    for i in range(5):
        require(c5[(i + 1) % 5] in adj[c5[i]], "C_5 edge missing")

    # Vertex-transitive Cayley graph: check exact existence of C_L through vertex 0 for L in (4, 8, 16)
    adj_set = [set(adj[u]) for u in range(n)]

    def find_cycle_from_0(target_len):
        dist = [999] * n
        dist[0] = 0
        dq = deque([0])
        while dq:
            u = dq.popleft()
            if dist[u] >= target_len - 1:
                continue
            for v in adj[u]:
                if dist[v] == 999:
                    dist[v] = dist[u] + 1
                    dq.append(v)

        def dfs(u, d, vis, path, sv):
            rem = target_len - d
            if rem == 1:
                if u > sv and 0 in adj_set[u]:
                    return path[:]
                return None
            for w in adj[u]:
                if (vis >> w) & 1:
                    continue
                if dist[w] > rem - 1:
                    continue
                path.append(w)
                res = dfs(w, d + 1, vis | (1 << w), path, sv)
                if res is not None:
                    return res
                path.pop()
            return None

        for v in adj[0]:
            res = dfs(v, 1, 1 | (1 << v), [0, v], v)
            if res is not None:
                return res
        return None

    c4 = find_cycle_from_0(4)
    c8 = find_cycle_from_0(8)
    c16 = find_cycle_from_0(16)
    require(c4 is None, "unexpected C_4 in Cay(A_5)")
    require(c8 is None, "unexpected C_8 in Cay(A_5)")
    require(c16 is not None and len(c16) == 16 and len(set(c16)) == 16, "expected C_16 in Cay(A_5)")
    for i in range(16):
        require(c16[(i + 1) % 16] in adj_set[c16[i]], "invalid C_16 edge")

    first_pow2 = 16
    require(first_pow2 == expect_first_pow2,
            "Cay(A_5) first power-of-2 cycle is %d, expected %d" % (first_pow2, expect_first_pow2))
    print("[#64] Cay(A_5, {(01)(23), (01234)^{+-1}}): n=%d cubic non-bipartite, C4=0, C8=0, first_pow2=C%d [VERIFIED]"
          % (n, first_pow2))


if __name__ == "__main__":
    if "--plant" in sys.argv:
        check_erdos_64_a5_nearmiss(8)
    if "--self-test" in sys.argv:
        try:
            check_erdos_64_a5_nearmiss(8)
        except SystemExit as exc:
            if exc.code != 10:
                raise
        else:
            raise SystemExit("missed wrong cycle length")
        check_erdos_64_a5_nearmiss()
        print("CONTROL_OK")
    else:
        check_erdos_64_a5_nearmiss()
