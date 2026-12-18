#!/usr/bin/env python3
"""
Ancillary computational verification script for:
  "The Vicinal Preorder Dictionary for Dani-Mainkar Graph Lie Algebras"

Verifies the closed-form dimension formulas against exact linear algebra:
  - Over F_10007 (char != 2):
      * Der, QDer, Cent, QCent, Comm on all non-isomorphic graphs with 1 <= |V| <= 6 (208 graphs)
      * Unreduced existential QDer and GDer (directly solving for witnesses D', D'') on all
        non-isomorphic graphs with 1 <= |V| <= 5 (52 graphs)
      * Bider, Bider+, Bider- on all non-isomorphic graphs with 1 <= |V| <= 5 (52 graphs)
  - Over F_2 (char = 2):
      * Der, QDer on all non-isomorphic graphs with 1 <= |V| <= 6 (208 graphs)
      * Unreduced existential QDer and Bider on all non-isomorphic graphs with 1 <= |V| <= 5 (52 graphs)

Zero external dependencies (Python 3 standard library only).
"""

import itertools
import time


def canonical_key(n, adj_mask):
    """Canonical representation of an undirected graph on n vertices up to isomorphism."""
    # Group by sorted degree sequence first for speed; full canonical min over permutations
    best = None
    for perm in itertools.permutations(range(n)):
        bits = 0
        idx = 0
        for i in range(n):
            pi = perm[i]
            for j in range(i + 1, n):
                pj = perm[j]
                if (adj_mask[pi] >> pj) & 1:
                    bits |= (1 << idx)
                idx += 1
        if best is None or bits < best:
            best = bits
    return best


def all_nonisomorphic_graphs(n):
    """Generate all non-isomorphic simple graphs on n vertices (exact for n <= 6)."""
    if n == 1:
        return [(1, [])]
    all_edges = list(itertools.combinations(range(n), 2))
    m_max = len(all_edges)
    seen_by_sig = {}
    results = []
    for mask in range(1 << m_max):
        adj = [0] * n
        edges = []
        for idx, (u, v) in enumerate(all_edges):
            if (mask >> idx) & 1:
                adj[u] |= (1 << v)
                adj[v] |= (1 << u)
                edges.append((u, v))
        deg_sig = tuple(sorted(a.bit_count() for a in adj))
        bucket = seen_by_sig.setdefault(deg_sig, set())
        ck = canonical_key(n, adj)
        if ck not in bucket:
            bucket.add(ck)
            results.append((n, edges))
    return results


def rank_mod(rows, p):
    """Exact sparse Gaussian elimination rank over F_p."""
    pivots = {}
    for r in rows:
        cur = {k: v % p for k, v in r.items() if v % p != 0}
        while cur:
            col = min(cur.keys())
            if col in pivots:
                piv = pivots[col]
                factor = cur[col]
                for pc, pv in piv.items():
                    nv = (cur.get(pc, 0) - factor * pv) % p
                    if nv == 0:
                        cur.pop(pc, None)
                    else:
                        cur[pc] = nv
            else:
                inv = 1 if p == 2 else pow(cur[col], p - 2, p)
                pivots[col] = {pc: (pv * inv) % p for pc, pv in cur.items()}
                break
    return len(pivots)


def graph_invariants(n, edges):
    N = [set() for _ in range(n)]
    for u, v in edges:
        N[u].add(v)
        N[v].add(u)
    N_closed = [N[u] | {u} for u in range(n)]
    U = [sum(1 for u in range(n) if N[w].issubset(N_closed[u])) for w in range(n)]
    vic_count = sum(U)

    vis = set()
    c_ge2 = 0
    v_iso = 0
    for u in range(n):
        if len(N[u]) == 0:
            v_iso += 1
        elif u not in vis:
            c_ge2 += 1
            stack = [u]
            while stack:
                x = stack.pop()
                if x not in vis:
                    vis.add(x)
                    stack.extend(N[x] - vis)
    return vic_count, U, c_ge2, v_iso


def make_bracket(n, edges):
    m = len(edges)
    edge_idx = {e: i for i, e in enumerate(edges)}
    dim = n + m

    # Precompute sparse bracket table: br[(i, j)] = (k, coeff) or None
    br = {}
    for (u, v), idx in edge_idx.items():
        br[(u, v)] = (n + idx, 1)
        br[(v, u)] = (n + idx, -1)
    return dim, br


def check_linear_operators(n, edges, p, check_char_ne_2=True):
    m = len(edges)
    dim, br = make_bracket(n, edges)
    vic_count, _, c_ge2, v_iso = graph_invariants(n, edges)
    nvars = dim * dim

    def idx(r, c):
        return r * dim + c

    # Precompute incident pairs for fast equation assembly
    # For each j, list of (r, k, val) such that [r, j] = val * e_k
    left_br = [[] for _ in range(dim)]
    right_br = [[] for _ in range(dim)]
    for (a, b), (k, val) in br.items():
        left_br[b].append((a, k, val))
        right_br[a].append((b, k, val))

    # 1. Der(n_G): D([i, j]) = [D(i), j] + [i, D(j)] for i < j
    eqs_der = []
    for i in range(dim):
        for j in range(i + 1, dim):
            bij = br.get((i, j))
            # Collect all k that appear
            rows_by_k = {}
            if bij is not None:
                r0, v0 = bij
                for k in range(dim):
                    rows_by_k.setdefault(k, {})[idx(k, r0)] = v0
            for r, k, v in left_br[j]:
                d = rows_by_k.setdefault(k, {})
                c = idx(r, i)
                d[c] = d.get(c, 0) - v
            for r, k, v in right_br[i]:
                d = rows_by_k.setdefault(k, {})
                c = idx(r, j)
                d[c] = d.get(c, 0) - v
            for row in rows_by_k.values():
                if row:
                    eqs_der.append(row)
    dim_der = nvars - rank_mod(eqs_der, p)
    pred_der = vic_count + n * m
    assert dim_der == pred_der, f"Der mismatch (p={p}) on n={n}, {edges}: {dim_der} vs {pred_der}"

    # 2. QDer(n_G): D'([i, j]) = [D(i), j] + [i, D(j)]
    # Equivalent to: for all i < j with [i, j] = 0, [D(i), j] + [i, D(j)] = 0
    # (since for [i, j] = e_k, D'(e_k) is uniquely defined by the RHS, because edges are linearly independent!)
    eqs_qder = []
    for i in range(dim):
        for j in range(i + 1, dim):
            if (i, j) in br:
                continue
            rows_by_k = {}
            for r, k, v in left_br[j]:
                d = rows_by_k.setdefault(k, {})
                c = idx(r, i)
                d[c] = d.get(c, 0) + v
            for r, k, v in right_br[i]:
                d = rows_by_k.setdefault(k, {})
                c = idx(r, j)
                d[c] = d.get(c, 0) + v
            for row in rows_by_k.values():
                if row:
                    eqs_qder.append(row)
    dim_qder = nvars - rank_mod(eqs_qder, p)
    pred_qder = vic_count + n * m + m * m + v_iso * m
    assert dim_qder == pred_qder, f"QDer mismatch (p={p}) on n={n}, {edges}: {dim_qder} vs {pred_qder}"

    if not check_char_ne_2:
        return

    # 3. Cent(n_G): phi([i, j]) = [phi(i), j] and phi([i, j]) = [i, phi(j)]
    eqs_cent = []
    for i in range(dim):
        for j in range(dim):
            bij = br.get((i, j))
            rows1 = {}
            rows2 = {}
            if bij is not None:
                r0, v0 = bij
                for k in range(dim):
                    rows1.setdefault(k, {})[idx(k, r0)] = v0
                    rows2.setdefault(k, {})[idx(k, r0)] = v0
            for r, k, v in left_br[j]:
                d = rows1.setdefault(k, {})
                c = idx(r, i)
                d[c] = d.get(c, 0) - v
            for r, k, v in right_br[i]:
                d = rows2.setdefault(k, {})
                c = idx(r, j)
                d[c] = d.get(c, 0) - v
            for row in rows1.values():
                if row:
                    eqs_cent.append(row)
            for row in rows2.values():
                if row:
                    eqs_cent.append(row)
    dim_cent = nvars - rank_mod(eqs_cent, p)
    pred_cent = c_ge2 + v_iso * n + n * m
    assert dim_cent == pred_cent, f"Cent mismatch (p={p}) on n={n}, {edges}: {dim_cent} vs {pred_cent}"

    # 4. QCent(n_G): [phi(i), j] = [i, phi(j)] for all i, j
    eqs_qcent = []
    for i in range(dim):
        for j in range(i, dim):
            rows_by_k = {}
            for r, k, v in left_br[j]:
                d = rows_by_k.setdefault(k, {})
                c = idx(r, i)
                d[c] = d.get(c, 0) + v
            for r, k, v in right_br[i]:
                d = rows_by_k.setdefault(k, {})
                c = idx(r, j)
                d[c] = d.get(c, 0) - v
            for row in rows_by_k.values():
                if row:
                    eqs_qcent.append(row)
    dim_qcent = nvars - rank_mod(eqs_qcent, p)
    pred_qcent = c_ge2 + v_iso * (n + m) + n * m + m * m
    assert dim_qcent == pred_qcent, f"QCent mismatch (p={p}) on n={n}, {edges}: {dim_qcent} vs {pred_qcent}"

    # 5. Comm(n_G) separately: [psi(i), i] = 0 and [psi(i), j] + [psi(j), i] = 0
    eqs_comm = []
    for i in range(dim):
        rows_by_k = {}
        for r, k, v in left_br[i]:
            d = rows_by_k.setdefault(k, {})
            c = idx(r, i)
            d[c] = d.get(c, 0) + v
        for row in rows_by_k.values():
            if row:
                eqs_comm.append(row)
        for j in range(i + 1, dim):
            rows_by_k = {}
            for r, k, v in left_br[j]:
                d = rows_by_k.setdefault(k, {})
                c = idx(r, i)
                d[c] = d.get(c, 0) + v
            for r, k, v in left_br[i]:
                d = rows_by_k.setdefault(k, {})
                c = idx(r, j)
                d[c] = d.get(c, 0) + v
            for row in rows_by_k.values():
                if row:
                    eqs_comm.append(row)
    dim_comm = nvars - rank_mod(eqs_comm, p)
    assert dim_comm == pred_qcent, f"Comm mismatch (p={p}) on n={n}, {edges}: {dim_comm} vs {pred_qcent}"


def check_existential_qder_gder(n, edges, p, check_gder=True):
    """Unreduced existential checks for QDer (over (D, D')) and GDer (over (D, D', D'')).
    Computes projected nullspace dim(pi_D(ker M)) = d^2 - rank(M) + rank(M|_{D=0})
    without any algebraic elimination of edge pairs."""
    m = len(edges)
    dim, br = make_bracket(n, edges)
    vic_count, _, _, v_iso = graph_invariants(n, edges)
    d2 = dim * dim
    pred_qder = vic_count + n * m + m * m + v_iso * m

    def idx(block, r, c):
        return block * d2 + r * dim + c

    left_br = [[] for _ in range(dim)]
    right_br = [[] for _ in range(dim)]
    for (a, b), (k, val) in br.items():
        left_br[b].append((a, k, val))
        right_br[a].append((b, k, val))

    # 1. Existential QDer: D'([i, j]) - [D(i), j] - [i, D(j)] = 0 for all i < j
    eqs_q = []
    eqs_q_witness = []
    for i in range(dim):
        for j in range(i + 1, dim):
            bij = br.get((i, j))
            rows_by_k = {}
            if bij is not None:
                r0, v0 = bij
                for k in range(dim):
                    rows_by_k.setdefault(k, {})[idx(1, k, r0)] = v0
            for r, k, v in left_br[j]:
                d = rows_by_k.setdefault(k, {})
                c = idx(0, r, i)
                d[c] = d.get(c, 0) - v
            for r, k, v in right_br[i]:
                d = rows_by_k.setdefault(k, {})
                c = idx(0, r, j)
                d[c] = d.get(c, 0) - v
            for row in rows_by_k.values():
                if row:
                    eqs_q.append(row)
                    wrow = {c: v for c, v in row.items() if c >= d2}
                    if wrow:
                        eqs_q_witness.append(wrow)
    dim_qder_ex = d2 - rank_mod(eqs_q, p) + rank_mod(eqs_q_witness, p)
    assert dim_qder_ex == pred_qder, (
        f"Existential QDer mismatch (p={p}) on n={n}, {edges}: {dim_qder_ex} vs {pred_qder}"
    )

    if not check_gder:
        return

    # 2. Existential GDer: D''([i, j]) - [D(i), j] - [i, D'(j)] = 0 for all ordered pairs (i, j)
    eqs_g = []
    eqs_g_witness = []
    for i in range(dim):
        for j in range(dim):
            bij = br.get((i, j))
            rows_by_k = {}
            if bij is not None:
                r0, v0 = bij
                for k in range(dim):
                    rows_by_k.setdefault(k, {})[idx(2, k, r0)] = v0
            for r, k, v in left_br[j]:
                d = rows_by_k.setdefault(k, {})
                c = idx(0, r, i)
                d[c] = d.get(c, 0) - v
            for r, k, v in right_br[i]:
                d = rows_by_k.setdefault(k, {})
                c = idx(1, r, j)
                d[c] = d.get(c, 0) - v
            for row in rows_by_k.values():
                if row:
                    eqs_g.append(row)
                    wrow = {c: v for c, v in row.items() if c >= d2}
                    if wrow:
                        eqs_g_witness.append(wrow)
    dim_gder_ex = d2 - rank_mod(eqs_g, p) + rank_mod(eqs_g_witness, p)
    assert dim_gder_ex == pred_qder, (
        f"Existential GDer mismatch (p={p}) on n={n}, {edges}: {dim_gder_ex} vs {pred_qder}"
    )


def check_biderivations(n, edges, p, check_sym_skew=True):
    m = len(edges)
    dim, br = make_bracket(n, edges)
    _, U, _, _ = graph_invariants(n, edges)
    nvars = dim ** 3

    def idx(k, i, j):
        return (k * dim + i) * dim + j

    left_br = [[] for _ in range(dim)]
    right_br = [[] for _ in range(dim)]
    for (a, b), (k, val) in br.items():
        left_br[b].append((a, k, val))
        right_br[a].append((b, k, val))

    rows = []
    # Slot 1: delta([i1, i2], j) = [delta(i1, j), i2] + [i1, delta(i2, j)]
    for i1 in range(dim):
        for i2 in range(i1 + 1, dim):
            b12 = br.get((i1, i2))
            for j in range(dim):
                rows_by_k = {}
                if b12 is not None:
                    r0, v0 = b12
                    for k in range(dim):
                        rows_by_k.setdefault(k, {})[idx(k, r0, j)] = v0
                for r, k, v in left_br[i2]:
                    d = rows_by_k.setdefault(k, {})
                    c = idx(r, i1, j)
                    d[c] = d.get(c, 0) - v
                for r, k, v in right_br[i1]:
                    d = rows_by_k.setdefault(k, {})
                    c = idx(r, i2, j)
                    d[c] = d.get(c, 0) - v
                for row in rows_by_k.values():
                    if row:
                        rows.append(row)

    # Slot 2: delta(i, [j1, j2]) = [delta(i, j1), j2] + [j1, delta(i, j2)]
    for i in range(dim):
        for j1 in range(dim):
            for j2 in range(j1 + 1, dim):
                b12 = br.get((j1, j2))
                rows_by_k = {}
                if b12 is not None:
                    r0, v0 = b12
                    for k in range(dim):
                        rows_by_k.setdefault(k, {})[idx(k, i, r0)] = v0
                for r, k, v in left_br[j2]:
                    d = rows_by_k.setdefault(k, {})
                    c = idx(r, i, j1)
                    d[c] = d.get(c, 0) - v
                for r, k, v in right_br[j1]:
                    d = rows_by_k.setdefault(k, {})
                    c = idx(r, i, j2)
                    d[c] = d.get(c, 0) - v
                for row in rows_by_k.values():
                    if row:
                        rows.append(row)

    dim_bider = nvars - rank_mod(rows, p)
    pred_bider = sum(u * u for u in U) + n * n * m
    assert dim_bider == pred_bider, f"Bider mismatch (p={p}) on n={n}, {edges}: {dim_bider} vs {pred_bider}"

    if not check_sym_skew:
        return

    # Skew-symmetric biderivations: T(k, i, j) + T(k, j, i) = 0
    skew_rows = list(rows)
    for k in range(dim):
        for i in range(dim):
            skew_rows.append({idx(k, i, i): 1})
            for j in range(i + 1, dim):
                skew_rows.append({idx(k, i, j): 1, idx(k, j, i): 1})
    dim_skew = nvars - rank_mod(skew_rows, p)
    pred_skew = sum(u * (u - 1) // 2 for u in U) + (n * (n - 1) // 2) * m
    assert dim_skew == pred_skew, f"Bider- mismatch (p={p}) on n={n}, {edges}: {dim_skew} vs {pred_skew}"

    # Symmetric biderivations: T(k, i, j) - T(k, j, i) = 0
    sym_rows = list(rows)
    for k in range(dim):
        for i in range(dim):
            for j in range(i + 1, dim):
                sym_rows.append({idx(k, i, j): 1, idx(k, j, i): -1})
    dim_sym = nvars - rank_mod(sym_rows, p)
    pred_sym = sum(u * (u + 1) // 2 for u in U) + (n * (n + 1) // 2) * m
    assert dim_sym == pred_sym, f"Bider+ mismatch (p={p}) on n={n}, {edges}: {dim_sym} vs {pred_sym}"


def main():
    t0 = time.time()
    graphs_by_n = {}
    for n in range(1, 7):
        gs = all_nonisomorphic_graphs(n)
        graphs_by_n[n] = gs
        print(f"Generated {len(gs)} non-isomorphic graphs on n = {n} vertices.")

    # 1. Linear operators up to n = 6 over F_10007 and F_2
    total_lin = 0
    for n in range(1, 7):
        for _, edges in graphs_by_n[n]:
            check_linear_operators(n, edges, p=10007, check_char_ne_2=True)
            check_linear_operators(n, edges, p=2, check_char_ne_2=False)
            total_lin += 1
        print(f"  [OK] n = {n}: Der, QDer, Cent, QCent, Comm (F_10007) & Der, QDer (F_2) verified on all {len(graphs_by_n[n])} graphs.")

    # 2. Unreduced existential QDer/GDer and Biderivations up to n = 5 over F_10007 and F_2
    total_bider = 0
    for n in range(1, 6):
        for _, edges in graphs_by_n[n]:
            check_existential_qder_gder(n, edges, p=10007, check_gder=True)
            check_existential_qder_gder(n, edges, p=2, check_gder=False)
            check_biderivations(n, edges, p=10007, check_sym_skew=True)
            check_biderivations(n, edges, p=2, check_sym_skew=False)
            total_bider += 1
        print(
            f"  [OK] n = {n}: Existential QDer/GDer, Bider, Bider+, Bider- (F_10007) "
            f"& Existential QDer, Bider (F_2) verified on all {len(graphs_by_n[n])} graphs."
        )

    dt = time.time() - t0
    print(f"\nALL CHECKS PASSED in {dt:.2f}s ({total_lin} graphs for linear ops, {total_bider} graphs for existential QDer/GDer & biderivations).")


if __name__ == "__main__":
    main()
