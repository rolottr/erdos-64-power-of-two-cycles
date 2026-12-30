#!/usr/bin/env python3
"""Deterministic pure-Python verifier for Erdős Problem #64.

Independently verifies (with exact integer bitmask Meet-in-the-Middle arithmetic,
zero external dependencies, and zero bare asserts):
  1. Calibration suite (K4, Petersen, Heawood, Mobius-Kantor, McGee): exact C4, C8, C16 counts.
  2. t=1 near-cubic leaf-block witnesses (n=59, 61, 63): simplicity, connectivity,
     exact degree sequence (2, 3, ..., 3), exact triangle count, C4=0, C8=0, exact C16 counts.
  3. ordinary cubic witnesses (n=72, 76, 90, 108, 120): simplicity, connectivity,
     3-regularity, exact triangle count, C4=0, C8=0, exact C16 counts (including C16=0 at
     n=90, 108, 120) and explicit simple C32 witness cycles on the C16=0 graphs.
  4. Non-abelian Cayley witnesses Z13 x_4 Z6 (n=78) and Z19 x_8 Z6 (n=114): exact 1-root
     MITM verification of C4=0, C8=0, and exact C16 counts through the identity vertex.
  5. Bridge-doubling spectrum-preservation verification on a t=1 leaf-block (subdivided
     Petersen, n=11 -> bridged cubic n=22).

Usage:
  python3 verify_64_compute.py
  python3 verify_64_compute.py --self-test
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

VIOLATION_EXIT = 10


class VerificationViolation(Exception):
    """Raised when any mathematical invariant fails verification."""


def require_cond(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationViolation(msg)


def build_adj(n: int, edges: Sequence[Tuple[int, int]]) -> Tuple[List[int], List[List[int]]]:
    adj_mask = [0] * n
    adj_list: List[List[int]] = [[] for _ in range(n)]
    seen = set()
    for u, v in edges:
        require_cond(0 <= u < n and 0 <= v < n and u != v, f"invalid edge ({u},{v}) for n={n}")
        key = (u, v) if u < v else (v, u)
        require_cond(key not in seen, f"duplicate edge {key}")
        seen.add(key)
        adj_mask[u] |= 1 << v
        adj_mask[v] |= 1 << u
        adj_list[u].append(v)
        adj_list[v].append(u)
    return adj_mask, adj_list


def is_connected(n: int, adj_mask: Sequence[int]) -> bool:
    if n == 0:
        return True
    vis = 1
    frontier = 1
    while frontier:
        nxt = 0
        f = frontier
        while f:
            lsb = f & -f
            u = lsb.bit_length() - 1
            f ^= lsb
            nxt |= adj_mask[u]
        nxt &= ~vis
        vis |= nxt
        frontier = nxt
    return vis == (1 << n) - 1


def popcount(x: int) -> int:
    return bin(x).count("1")


def count_triangles(n: int, adj_mask: Sequence[int], adj_list: Sequence[Sequence[int]]) -> int:
    total = 0
    for u in range(n):
        au = adj_mask[u]
        for v in adj_list[u]:
            if v > u:
                total += popcount(au & adj_mask[v])
    return total // 3


def count_c4(n: int, adj_mask: Sequence[int]) -> int:
    total = 0
    for u in range(n):
        au = adj_mask[u]
        for v in range(u + 1, n):
            c = popcount(au & adj_mask[v])
            total += (c * (c - 1)) >> 1
    return total >> 1


def count_even_cycles_mitm(
    n: int,
    adj_mask: Sequence[int],
    length: int,
    single_root_zero: bool = False,
) -> int:
    """Exact simple even-cycle count of length L via Meet-in-the-Middle half-paths."""
    if n < length:
        return 0
    half = length >> 1
    total = 0
    r_max = 0 if single_root_zero else (n - length)

    for r in range(r_max + 1):
        base_forb = (1 << r) if single_root_zero else ((1 << (r + 1)) - 1)
        if popcount(adj_mask[r] & ~base_forb) < 2:
            continue

        # Iterative DFS for simple paths of exact length `half` starting at r
        buckets: Dict[int, List[int]] = {}
        stack: List[Tuple[int, int, int, int]] = [(r, half, base_forb, 0)]
        while stack:
            cur, rem, forb, imask = stack.pop()
            cand = adj_mask[cur] & ~forb
            if rem == 1:
                while cand:
                    lsb = cand & -cand
                    nxt = lsb.bit_length() - 1
                    cand ^= lsb
                    lst = buckets.get(nxt)
                    if lst is None:
                        buckets[nxt] = [imask]
                    else:
                        lst.append(imask)
            else:
                rem1 = rem - 1
                while cand:
                    lsb = cand & -cand
                    nxt = lsb.bit_length() - 1
                    cand ^= lsb
                    stack.append((nxt, rem1, forb | lsb, imask | lsb))

        for m, masks in buckets.items():
            sz = len(masks)
            if sz < 2:
                continue
            for i in range(sz):
                mi = masks[i]
                for j in range(i + 1, sz):
                    if (mi & masks[j]) == 0:
                        total += 1
    return total


def verify_explicit_cycle(
    n: int, adj_mask: Sequence[int], cyc: Sequence[int], expected_len: int, tag: str
) -> None:
    require_cond(len(cyc) == expected_len, f"{tag}: cycle length {len(cyc)} != {expected_len}")
    require_cond(len(set(cyc)) == expected_len, f"{tag}: cycle vertices not all distinct")
    for i in range(expected_len):
        u = cyc[i]
        v = cyc[(i + 1) % expected_len]
        require_cond(0 <= u < n and 0 <= v < n, f"{tag}: vertex out of range in cycle")
        require_cond(((adj_mask[u] >> v) & 1) == 1, f"{tag}: missing edge ({u},{v}) in cycle")


def verify_witness_record(
    tag: str,
    n: int,
    edges: Sequence[Tuple[int, int]],
    expected_deg_sorted: Sequence[int],
    expected_tris: int,
    expected_c4: int,
    expected_c8: int,
    expected_c16: int,
    c32_witness: Optional[Sequence[int]] = None,
) -> Dict[str, int]:
    """Real witness verification kernel called from both main() and --self-test."""
    adj_mask, adj_list = build_adj(n, edges)
    require_cond(is_connected(n, adj_mask), f"{tag}: graph is disconnected")
    degs = sorted(len(adj_list[u]) for u in range(n))
    require_cond(degs == list(expected_deg_sorted), f"{tag}: degree sequence mismatch")
    tris = count_triangles(n, adj_mask, adj_list)
    require_cond(tris == expected_tris, f"{tag}: triangles {tris} != {expected_tris}")
    c4 = count_c4(n, adj_mask)
    require_cond(c4 == expected_c4, f"{tag}: C4 count {c4} != {expected_c4}")
    c8 = count_even_cycles_mitm(n, adj_mask, 8)
    require_cond(c8 == expected_c8, f"{tag}: C8 count {c8} != {expected_c8}")
    c16 = count_even_cycles_mitm(n, adj_mask, 16)
    require_cond(c16 == expected_c16, f"{tag}: C16 count {c16} != {expected_c16}")
    if c32_witness is not None:
        verify_explicit_cycle(n, adj_mask, c32_witness, 32, tag)
    return {"n": n, "m": len(edges), "tris": tris, "c4": c4, "c8": c8, "c16": c16}


def make_semidirect_cayley(p: int, d: int, c: int, s_gens: Sequence[Tuple[int, int]]) -> Tuple[int, List[Tuple[int, int]]]:
    """Build Cayley graph on Z_p rtimes_c Z_d with generator set s_gens."""
    n = p * d
    cpow = [1] * d
    for i in range(1, d):
        cpow[i] = (cpow[i - 1] * c) % p
    edge_set = set()
    for y1 in range(d):
        for x1 in range(p):
            u = y1 * p + x1
            for x2, y2 in s_gens:
                x = (x1 + cpow[y1] * x2) % p
                y = (y1 + y2) % d
                v = y * p + x
                if u != v:
                    edge_set.add((u, v) if u < v else (v, u))
    return n, sorted(edge_set)


def verify_cayley_witness(
    tag: str,
    p: int,
    d: int,
    c: int,
    s_gens: Sequence[Tuple[int, int]],
    expected_c4_root: int,
    expected_c8_root: int,
    expected_c16_root: int,
) -> Dict[str, int]:
    n, edges = make_semidirect_cayley(p, d, c, s_gens)
    adj_mask, adj_list = build_adj(n, edges)
    require_cond(is_connected(n, adj_mask), f"{tag}: Cayley graph disconnected")
    require_cond(all(len(adj_list[u]) == 3 for u in range(n)), f"{tag}: not 3-regular")
    c4_r = count_even_cycles_mitm(n, adj_mask, 4, single_root_zero=True)
    c8_r = count_even_cycles_mitm(n, adj_mask, 8, single_root_zero=True)
    c16_r = count_even_cycles_mitm(n, adj_mask, 16, single_root_zero=True)
    require_cond(c4_r == expected_c4_root, f"{tag}: root C4 {c4_r} != {expected_c4_root}")
    require_cond(c8_r == expected_c8_root, f"{tag}: root C8 {c8_r} != {expected_c8_root}")
    require_cond(c16_r == expected_c16_root, f"{tag}: root C16 {c16_r} != {expected_c16_root}")
    return {"n": n, "m": len(edges), "c4_root": c4_r, "c8_root": c8_r, "c16_root": c16_r}


def make_petersen() -> Tuple[int, List[Tuple[int, int]]]:
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
        edges.append((i, 5 + i))
    return 10, sorted((min(u, v), max(u, v)) for u, v in edges)


def make_lcf(n: int, unit: Sequence[int]) -> Tuple[int, List[Tuple[int, int]]]:
    edges = set()
    L = len(unit)
    for i in range(n):
        a, b = i, (i + 1) % n
        edges.add((min(a, b), max(a, b)))
        c = (i + unit[i % L]) % n
        edges.add((min(i, c), max(i, c)))
    return n, sorted(edges)


def verify_bridge_doubling() -> Dict[str, int]:
    """Verify bridge-doubling spectrum preservation on subdivided Petersen (n=11 -> 22)."""
    n_p, edges_p = make_petersen()
    # Subdivide edge (0, 1) with new port vertex 10 of degree 2
    leaf_edges = [e for e in edges_p if e != (0, 1)] + [(0, 10), (1, 10)]
    n_leaf = n_p + 1
    adj_m, adj_l = build_adj(n_leaf, leaf_edges)
    require_cond(sorted(len(adj_l[u]) for u in range(n_leaf)) == [2] + [3] * (n_leaf - 1), "leaf deg mismatch")
    c4_l = count_c4(n_leaf, adj_m)
    c8_l = count_even_cycles_mitm(n_leaf, adj_m, 8)
    c16_l = count_even_cycles_mitm(n_leaf, adj_m, 16)

    # Bridge two copies at port vertex 10 and 10+11=21
    dbl_edges = list(leaf_edges) + [(u + n_leaf, v + n_leaf) for u, v in leaf_edges] + [(10, 21)]
    n_dbl = 2 * n_leaf
    adj_dm, adj_dl = build_adj(n_dbl, dbl_edges)
    require_cond(is_connected(n_dbl, adj_dm), "doubled graph disconnected")
    require_cond(all(len(adj_dl[u]) == 3 for u in range(n_dbl)), "doubled graph not 3-regular")
    c4_d = count_c4(n_dbl, adj_dm)
    c8_d = count_even_cycles_mitm(n_dbl, adj_dm, 8)
    c16_d = count_even_cycles_mitm(n_dbl, adj_dm, 16)
    require_cond(c4_d == 2 * c4_l and c8_d == 2 * c8_l and c16_d == 2 * c16_l,
                 "bridge doubling failed spectrum preservation")
    return {"n_leaf": n_leaf, "n_dbl": n_dbl, "c4_leaf": c4_l, "c8_leaf": c8_l, "c16_leaf": c16_l}


def load_witnesses() -> Dict[str, dict]:
    wpath = Path(__file__).resolve().parent / "witnesses.json"
    with wpath.open("r", encoding="utf-8") as fh:
        return json.load(fh)


def run_all_checks(witnesses: Dict[str, dict]) -> None:
    # 1. Calibration suite
    calib_specs = [
        ("K4", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], [3] * 4, 4, 3, 0, 0),
        ("Petersen", *make_petersen(), [3] * 10, 0, 0, 15, 0),
        ("Heawood", *make_lcf(14, [5, -5]), [3] * 14, 0, 0, 21, 0),
        ("MobiusKantor", *make_lcf(16, [5, -5]), [3] * 16, 0, 0, 30, 6),
        ("McGee", *make_lcf(24, [12, 7, -7]), [3] * 24, 0, 0, 34, 492),
    ]
    for name, n, edges, dseq, tris, ec4, ec8, ec16 in calib_specs:
        res = verify_witness_record(name, n, edges, dseq, tris, ec4, ec8, ec16)
        print(f"[CALIB OK] {name:14s} n={res['n']:2d} m={res['m']:2d} tris={res['tris']:2d} C4={res['c4']} C8={res['c8']:2d} C16={res['c16']:3d}")

    # 2. t=1 near-cubic leaf-blocks
    leaf_results = {}
    for tag, exp_n, exp_tris, exp_c16 in [
        ("ULTRADEEP_BEST_n59", 59, 18, 10),
        ("ULTRADEEP_BEST_n61", 61, 18, 8),
        ("ULTRADEEP_BEST_n63", 63, 18, 8),
    ]:
        w = witnesses[tag]
        edges = [tuple(e) for e in w["edges"]]
        res = verify_witness_record(
            tag, exp_n, edges, [2] + [3] * (exp_n - 1), exp_tris, 0, 0, exp_c16
        )
        leaf_results[tag] = res
        tri_frac = (3 * res["tris"]) / res["n"]
        print(
            f"[LEAF  OK] {tag:22s} n={res['n']:2d} m={res['m']:2d} tris={res['tris']:2d} "
            f"(tri_v_frac={tri_frac:.4f}) C4={res['c4']} C8={res['c8']} C16={res['c16']}"
        )

    # 3. ordinary cubic witnesses (near-misses + C16=0 with explicit C32!)
    cubic_results = {}
    for tag, exp_n, exp_tris, exp_c16, has_c32 in [
        ("LOW_C16_cubic_72", 72, 20, 8, False),
        ("LOW_C16_cubic_76", 76, 22, 4, False),
        ("ZERO_C4_C8_C16_cubic_90", 90, 26, 0, True),
        ("ZERO_C4_C8_C16_cubic_108", 108, 29, 0, True),
        ("ZERO_C4_C8_C16_cubic_120", 120, 32, 0, True),
    ]:
        w = witnesses[tag]
        edges = [tuple(e) for e in w["edges"]]
        c32_w = w["c32_witness"] if has_c32 else None
        require_cond(not has_c32 or isinstance(c32_w, list), f"{tag}: missing cycle")
        res = verify_witness_record(
            tag, exp_n, edges, [3] * exp_n, exp_tris, 0, 0, exp_c16, c32_witness=c32_w
        )
        cubic_results[tag] = res
        tri_frac = (3 * res["tris"]) / res["n"]
        print(
            f"[CUBIC OK] {tag:24s} n={res['n']:3d} m={res['m']:3d} tris={res['tris']:2d} "
            f"(tri_v_frac={tri_frac:.4f}) C4={res['c4']} C8={res['c8']} C16={res['c16']} "
            f"C32_witness={'YES(len=32)' if has_c32 else 'n/a'}"
        )

    # 4. Non-abelian Cayley witnesses: Z13 rtimes_4 Z6 (n=78) and Z19 rtimes_8 Z6 (n=114)
    # In Z_p rtimes_c Z_6: (0, 3) has order 2 (if c^3 = -1 mod p: 4^3=64=-1 mod 13; 8^3=512=18=-1 mod 19!),
    # and (1, 2) has order 3 since 1 + c^2 + c^4 = 0 mod p (1+3+9=13=0 mod 13; 1+7+11=19=0 mod 19)!
    # Inverse of (1, 2) is (-c^4, 4) = (4, 4) mod 13 and (8, 4) mod 19!
    cay78 = verify_cayley_witness("Z13x4Z6", 13, 6, 4, [(0, 3), (1, 2), (4, 4)], 0, 0, 48)
    print(f"[CAYLEY OK] Z13x4Z6  n={cay78['n']:3d} deg=3 C4@0={cay78['c4_root']} C8@0={cay78['c8_root']} C16@0={cay78['c16_root']}")
    cay114 = verify_cayley_witness("Z19x8Z6", 19, 6, 8, [(0, 3), (1, 2), (8, 4)], 0, 0, 40)
    print(f"[CAYLEY OK] Z19x8Z6  n={cay114['n']:3d} deg=3 C4@0={cay114['c4_root']} C8@0={cay114['c8_root']} C16@0={cay114['c16_root']}")

    # 5. Bridge-doubling spectrum check
    dbl = verify_bridge_doubling()
    print(
        f"[BRIDGE OK] subPetersen n_leaf={dbl['n_leaf']} -> n_dbl={dbl['n_dbl']} "
        f"(C4,C8,C16)=({dbl['c4_leaf']},{dbl['c8_leaf']},{dbl['c16_leaf']}) -> x2 exact"
    )


    require_cond(set(witnesses) == set(leaf_results) | set(cubic_results), "record set mismatch")
    for tag, result in {**leaf_results, **cubic_results}.items():
        for key in ("n", "tris", "c16"):
            require_cond(witnesses[tag][key] == result[key], f"{tag}: incorrect {key} metadata")


def run_self_test(witnesses: Dict[str, dict]) -> int:
    """Direction-aware self-test mutating real inputs into verify_witness_record()."""
    w61 = witnesses["ULTRADEEP_BEST_n61"]
    edges61 = [tuple(e) for e in w61["edges"]]

    # Planted violation 1: tighten expected_c16 from 8 -> 0 on real ULTRADEEP_BEST_n61
    caught_1 = False
    try:
        verify_witness_record("PLANTED_TIGHT_C16", 61, edges61, [2] + [3] * 60, 18, 0, 0, 0)
    except VerificationViolation as exc:
        caught_1 = True
        print(f"VIOLATION: planted_tight_c16 caught ({exc})")
    if not caught_1:
        print("SELF-TEST ERROR: planted_tight_c16 failed to trigger violation")
        return 1

    # Planted violation 2: tamper an edge in ZERO_C4_C8_C16_cubic_90 to break 3-regularity / C4
    w90 = witnesses["ZERO_C4_C8_C16_cubic_90"]
    edges90 = [tuple(e) for e in w90["edges"]]
    tampered_90 = list(edges90[:-1])
    caught_2 = False
    try:
        verify_witness_record(
            "PLANTED_TAMPER_CUBIC90", 90, tampered_90, [3] * 90, 26, 0, 0, 0,
            c32_witness=w90["c32_witness"],
        )
    except VerificationViolation as exc:
        caught_2 = True
        print(f"VIOLATION: planted_tamper_cubic90 caught ({exc})")
    if not caught_2:
        print("SELF-TEST ERROR: planted_tamper_cubic90 failed to trigger violation")
        return 1

    # Positive control: restore unmodified real witnesses -> MUST pass cleanly
    try:
        verify_witness_record("CONTROL_LEAF_n61", 61, edges61, [2] + [3] * 60, 18, 0, 0, 8)
        verify_witness_record(
            "CONTROL_CUBIC_90", 90, edges90, [3] * 90, 26, 0, 0, 0,
            c32_witness=w90["c32_witness"],
        )
    except VerificationViolation as exc:
        print(f"SELF-TEST ERROR: positive control failed unexpectedly ({exc})")
        return 1

    print("CONTROL_OK")
    return 0


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Erdős #64 compute witnesses.")
    parser.add_argument("--self-test", action="store_true", help="Run planted-violation and control self-test.")
    parser.add_argument("--plant", action="store_true", help="Exit 10 on planted violation.")
    args = parser.parse_args(argv)

    witnesses = load_witnesses()

    if args.plant:
        w61 = witnesses["ULTRADEEP_BEST_n61"]
        edges61 = [tuple(e) for e in w61["edges"]]
        try:
            verify_witness_record("PLANTED_TIGHT_C16", 61, edges61, [2] + [3] * 60, 18, 0, 0, 0)
        except VerificationViolation as exc:
            print(f"VIOLATION: {exc}")
            return VIOLATION_EXIT
        return 1

    if args.self_test:
        return run_self_test(witnesses)

    try:
        run_all_checks(witnesses)
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}")
        return VIOLATION_EXIT

    print("ALL_COMPUTE_WITNESSES_VERIFIED_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
