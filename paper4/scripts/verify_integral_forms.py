#!/usr/bin/env python3
"""
Exact zero-dependency verification script for Paper 4:
  Flattening-SNF Rigidity, Integral Complement Duality, and Equal-Power
  Tensor Incomparability for Dani-Mainkar Graph Lie Lattices.

Uses only the Python 3 standard library (exact integer/rational arithmetic).
Verifies:
  1. Witness 1 (2x2x2 symmetric tensor warm-up): rational equivalence,
     exact integer SNFs, mod-2 collapse to W, invertible-slice counts.
  2. Universal flattening-SNF triviality on all 208 graphs (|V| <= 6).
  3. Unified parametric family L_G(d) for all three minimal non-threshold
     graphs G in {2K_2, P_4, C_4}: exact Q-isomorphisms (P_d, Q_d), exact
     integer SNFs, exact bad-reduction locus {p | d}, invertible-slice
     counts, and invertibility-radical dimensions at N = 1, 2.
  4. Direct-sum lift to H + 2K_2 (verified on 3K_2 at N=1,2 and P_4+2K_2).
  5. Explicit C_5 family L_{C_5}(d) and exhaustive primal mod-2 separation
     + exact integer SNF verification across all 124/124 non-threshold
     graphs with delta(G) >= 1 on |V| <= 6.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
import time


# =====================================================================
# 0. Exact Linear Algebra & Integer Smith Normal Form (Zero-Dependency)
# =====================================================================

def mat_mul(A, B):
    m, k, n = len(A), len(A[0]), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def mat_trans(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_add(A, B, scale=1):
    return [[A[i][j] + scale * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_kron(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    return [[A[i // rb][j // cb] * B[i % rb][j % cb] for j in range(ca * cb)] for i in range(ra * rb)]


def mat_blk_diag(A, B):
    na, nb = len(A), len(B)
    M = [[0] * (na + nb) for _ in range(na + nb)]
    for i in range(na):
        for j in range(na):
            M[i][j] = A[i][j]
    for i in range(nb):
        for j in range(nb):
            M[na + i][na + j] = B[i][j]
    return M


def det_exact(M):
    """Exact integer/rational determinant via Bareiss / fraction-free elimination."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det *= A[c][c]
        inv = 1 / A[c][c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                f = A[i][c] * inv
                for j in range(c, n):
                    A[i][j] -= f * A[c][j]
    assert det.denominator == 1
    return det.numerator


def inv_mat_frac(M):
    n = len(M)
    A = [
        [Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        inv = 1 / A[c][c]
        A[c] = [x * inv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[c][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def smith_normal_form_diag(M):
    """
    Exact Smith Normal Form diagonal (positive invariant factors in nondecreasing order,
    followed by zeros up to min(rows, cols)) over Z.
    """
    if not M or not M[0]:
        return []
    m, n = len(M), len(M[0])
    A = [[int(x) for x in row] for row in M]
    r = 0
    while r < m and r < n:
        # Find nonzero entry of smallest absolute value in submatrix A[r:, r:]
        best = None
        best_pos = None
        for i in range(r, m):
            for j in range(r, n):
                v = abs(A[i][j])
                if v != 0 and (best is None or v < best):
                    best = v
                    best_pos = (i, j)
        if best_pos is None:
            break
        pi, pj = best_pos
        if pi != r:
            A[r], A[pi] = A[pi], A[r]
        if pj != r:
            for i in range(m):
                A[i][r], A[i][pj] = A[i][pj], A[i][r]
        if A[r][r] < 0:
            A[r] = [-x for x in A[r]]

        # Reduce row r and col r until A[r][r] divides all entries in A[r:, r:]
        while True:
            changed = False
            piv = A[r][r]
            for i in range(r + 1, m):
                if A[i][r] != 0:
                    q = A[i][r] // piv
                    if q != 0:
                        for j in range(r, n):
                            A[i][j] -= q * A[r][j]
                    if A[i][r] != 0:
                        A[r], A[i] = A[i], A[r]
                        if A[r][r] < 0:
                            A[r] = [-x for x in A[r]]
                        changed = True
                        break
            if changed:
                continue
            piv = A[r][r]
            for j in range(r + 1, n):
                if A[r][j] != 0:
                    q = A[r][j] // piv
                    if q != 0:
                        for i in range(r, m):
                            A[i][j] -= q * A[i][r]
                    if A[r][j] != 0:
                        for i in range(m):
                            A[i][r], A[i][j] = A[i][j], A[i][r]
                        if A[r][r] < 0:
                            A[r] = [-x for x in A[r]]
                        changed = True
                        break
            if changed:
                continue
            # Check divisibility in lower-right block
            piv = A[r][r]
            bad = None
            for i in range(r + 1, m):
                for j in range(r + 1, n):
                    if A[i][j] % piv != 0:
                        bad = (i, j)
                        break
                if bad is not None:
                    break
            if bad is not None:
                bi, _ = bad
                for j in range(r, n):
                    A[r][j] += A[bi][j]
                continue
            break
        r += 1

    diag = [A[i][i] for i in range(min(m, n))]
    return diag


def flattenings_from_slices(slices):
    """
    Given m mode-3 slices (each an n1 x n2 integer matrix), return the three
    flattenings (F1, F2, F3) of sizes n1 x (n2*m), n2 x (n1*m), m x (n1*n2).
    """
    m = len(slices)
    if m == 0:
        return [], [], []
    n1, n2 = len(slices[0]), len(slices[0][0])
    F1 = [[slices[k][i][j] for k in range(m) for j in range(n2)] for i in range(n1)]
    F2 = [[slices[k][i][j] for k in range(m) for i in range(n1)] for j in range(n2)]
    F3 = [[slices[k][i][j] for i in range(n1) for j in range(n2)] for k in range(m)]
    return F1, F2, F3


def det_mod_p(M, p):
    n = len(M)
    A = [[x % p for x in row] for row in M]
    det = 1
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = (-det) % p
        det = (det * A[c][c]) % p
        inv = pow(A[c][c], p - 2, p)
        for i in range(c + 1, n):
            if A[i][c] != 0:
                f = (A[i][c] * inv) % p
                for j in range(c, n):
                    A[i][j] = (A[i][j] - f * A[c][j]) % p
    return det


def rank_mod_p(M, p):
    m, n = len(M), len(M[0])
    A = [[x % p for x in row] for row in M]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        for j in range(c, n):
            A[r][j] = (A[r][j] * inv) % p
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                for j in range(c, n):
                    A[i][j] = (A[i][j] - f * A[r][j]) % p
        r += 1
    return r


def rank_mod2_bits(rows_bits):
    basis = {}
    for x in rows_bits:
        while x:
            b = x.bit_length() - 1
            if b in basis:
                x ^= basis[b]
            else:
                basis[b] = x
                break
    return len(basis)


def invertible_slice_set(slices, p):
    """Return the set of coefficient tuples c in F_p^m whose slice sum c_k S_k is invertible mod p."""
    m = len(slices)
    n = len(slices[0])
    good = set()
    for coeffs in product(range(p), repeat=m):
        M = [
            [sum(coeffs[k] * slices[k][i][j] for k in range(m)) % p for j in range(n)]
            for i in range(n)
        ]
        if det_mod_p(M, p) != 0:
            good.add(coeffs)
    return good


def invertibility_radical_dim(slices, p):
    """
    Compute dim_{F_p} N(S), where
      N(S) = {R in S : for all S in S, S + R invertible <=> S invertible}.
    """
    m = len(slices)
    good = invertible_slice_set(slices, p)
    if not good:
        return m, 0
    x0 = next(iter(good))
    rad = []
    for x in good:
        r = tuple((x[k] - x0[k]) % p for k in range(m))
        if all(tuple((g[k] + r[k]) % p for k in range(m)) in good for g in good):
            rad.append(r)
    # |rad| = p^(dim N(S))
    dim = 0
    val = len(rad)
    while val > 1:
        assert val % p == 0
        val //= p
        dim += 1
    return dim, len(good)


def E_skew(n, a, b):
    M = [[0] * n for _ in range(n)]
    M[a][b] = 1
    M[b][a] = -1
    return M


# =====================================================================
# 1. Witness 1 (2x2x2 Symmetric Tensor Warm-Up)
# =====================================================================

def verify_witness_1():
    print("[1/5] Verifying Witness 1 (2x2x2 symmetric tensors T1 vs T2)...")
    T1 = [[[0] * 2 for _ in range(2)] for _ in range(2)]
    T1[0][0][0] = 1
    T1[1][1][1] = 1

    T2 = [[[0] * 2 for _ in range(2)] for _ in range(2)]
    T2[0][0][1] = T2[0][1][0] = T2[1][0][0] = 1
    T2[1][1][1] = 4

    A = [[Fraction(1), Fraction(-1)], [Fraction(2), Fraction(2)]]
    B = A
    C = [[x / 4 for x in row] for row in A]
    assert det_exact(A) == 4

    for p in range(2):
        for q in range(2):
            for r in range(2):
                val = sum(
                    A[p][i] * B[q][j] * C[r][k] * T1[i][j][k]
                    for i in range(2) for j in range(2) for k in range(2)
                )
                assert val == T2[p][q][r]

    slices1 = [[[T1[i][j][k] for j in range(2)] for i in range(2)] for k in range(2)]
    slices2 = [[[T2[i][j][k] for j in range(2)] for i in range(2)] for k in range(2)]
    for sl in (slices1, slices2):
        F1, F2, F3 = flattenings_from_slices(sl)
        assert smith_normal_form_diag(F1) == [1, 1]
        assert smith_normal_form_diag(F2) == [1, 1]
        assert smith_normal_form_diag(F3) == [1, 1]

    # Mod-2 reduction: T2 mod 2 == W, invertible slice counts 1 vs 2, dim N = 0 vs 1
    T2_mod2 = [[[T2[i][j][k] % 2 for k in range(2)] for j in range(2)] for i in range(2)]
    W = [[[0, 1], [1, 0]], [[1, 0], [0, 0]]]
    assert T2_mod2 == W
    assert invertibility_radical_dim(slices1, 2) == (0, 1)
    assert invertibility_radical_dim(slices2, 2) == (1, 2)
    print("      PASSED (rational equiv, SNFs=[1,1], mod-2 W collapse, dim N: 0 vs 1)")


# =====================================================================
# 2. All Non-Isomorphic Graphs on |V| <= 6 & Universal SNF Triviality
# =====================================================================

def all_graphs_up_to(max_n):
    by_n = {1: [()]}
    for n in range(2, max_n + 1):
        prev = by_n[n - 1]
        perms = list(permutations(range(n)))

        def canon(edges):
            best = None
            for p in perms:
                ne = tuple(sorted((p[u], p[v]) if p[u] < p[v] else (p[v], p[u]) for u, v in edges))
                if best is None or ne < best:
                    best = ne
            return best

        buckets = {}
        res = []
        for g in prev:
            for mask in range(1 << (n - 1)):
                ne = list(g) + [(u, n - 1) for u in range(n - 1) if (mask >> u) & 1]
                degs = [0] * n
                for u, v in ne:
                    degs[u] += 1
                    degs[v] += 1
                key = (len(ne), tuple(sorted(degs)))
                c = canon(ne)
                if c not in buckets.setdefault(key, set()):
                    buckets[key].add(c)
                    res.append(c)
        by_n[n] = res
    return by_n


def verify_universal_snf_triviality(graphs_by_n):
    print("[2/5] Verifying universal flattening-SNF triviality on all 208 graphs (|V| <= 6)...")
    total = 0
    for n, gs in graphs_by_n.items():
        for edges in gs:
            total += 1
            m = len(edges)
            if m == 0:
                continue
            n_noniso = len({u for e in edges for u in e})
            slices = [E_skew(n, u, v) for u, v in edges]
            F1, F2, F3 = flattenings_from_slices(slices)
            snf1 = [x for x in smith_normal_form_diag(F1) if x != 0]
            snf2 = [x for x in smith_normal_form_diag(F2) if x != 0]
            snf3 = [x for x in smith_normal_form_diag(F3) if x != 0]
            assert snf1 == [1] * n_noniso, (n, edges, snf1)
            assert snf2 == [1] * n_noniso, (n, edges, snf2)
            assert snf3 == [1] * m, (n, edges, snf3)
    assert total == 208
    print(f"      PASSED ({total} graphs verified: SNF(F1)=SNF(F2)=(1^n_{{>=1}}), SNF(F3)=(1^m))")


# =====================================================================
# 3. Unified Parametric Family L_G(d) for G in {2K_2, P_4, C_4}
# =====================================================================

def verify_minimal_non_threshold_families():
    print("[3/5] Verifying unified parametric families L_G(d) for G in {2K_2, P_4, C_4}...")
    # Standard graph slices on 4 vertices (ordered so edges of P_4 are 1-2-4-3 and C_4 is 1-2-4-3-1)
    A1 = E_skew(4, 0, 1)  # e_12
    B1 = E_skew(4, 2, 3)  # e_34
    C1 = E_skew(4, 1, 3)  # e_24
    D1 = E_skew(4, 0, 2)  # e_13

    A2 = mat_add(E_skew(4, 0, 1), E_skew(4, 2, 3))  # e_12 + e_34
    C2 = E_skew(4, 1, 2)  # e_23
    D2 = E_skew(4, 0, 3)  # e_14
    negA2 = [[-x for x in row] for row in A2]

    def P_mat(d):
        return [
            [d, 0, 0, 0],
            [0, 1, 0, 1],
            [0, 0, 0, -d],
            [-1, 0, 1, 0],
        ]

    def B2_mat(d):
        return mat_add(E_skew(4, 0, 2), E_skew(4, 0, 1), d)  # d*e_12 + e_13

    test_ds = [1, 2, 3, 4, 5, 6, 7, 10, 11, 15]
    for d in test_ds:
        P = P_mat(d)
        PT = mat_trans(P)
        assert det_exact(P) == d * d

        B2 = B2_mat(d)
        # Bracket compatibility: P^T S_i P = sum_j Q_{ij} G_j
        assert mat_mul(PT, mat_mul(A2, P)) == mat_add([[d * x for x in r] for r in A1], B1, d)
        assert mat_mul(PT, mat_mul(B2, P)) == [[d * d * x for x in r] for r in A1]
        assert mat_mul(PT, mat_mul(C2, P)) == [[-d * x for x in r] for r in C1]
        assert mat_mul(PT, mat_mul(D2, P)) == [[d * x for x in r] for r in D1]

        # Determinant of Q_d for each graph
        Q_2K2 = [[d, d], [d * d, 0]]
        Q_P4 = [[d, d, 0], [d * d, 0, 0], [0, 0, -d]]
        Q_C4 = [[d, d, 0, 0], [d * d, 0, 0, 0], [0, 0, -d, 0], [0, 0, 0, d]]
        assert det_exact(Q_2K2) == -(d ** 3)
        assert det_exact(Q_P4) == d ** 4
        assert det_exact(Q_C4) == d ** 5

        # Exact identity M_d^2 = d * M_d over Z where M_d = A2^{-1} B2(d) = -A2 * B2(d)
        Md = mat_mul(negA2, B2)
        assert mat_mul(Md, Md) == [[d * x for x in r] for r in Md]

        # Exact integer SNFs for all three families
        for name, slices, m in [
            ("2K2", [A2, B2], 2),
            ("P4", [A2, B2, C2], 3),
            ("C4", [A2, B2, C2, D2], 4),
        ]:
            F1, F2, F3 = flattenings_from_slices(slices)
            assert smith_normal_form_diag(F1) == [1, 1, 1, 1], (name, d)
            assert smith_normal_form_diag(F2) == [1, 1, 1, 1], (name, d)
            assert smith_normal_form_diag(F3) == [1] * m, (name, d)

    # Verify exact bad-reduction locus {p | d} and invertibility-radical dims at N=1 across primes
    for p in [2, 3, 5, 7]:
        for d in [1, 2, 3, 5, 6, 7]:
            B2 = B2_mat(d)
            bad = (d % p == 0)
            # 2K2
            r_dim, inv_cnt = invertibility_radical_dim([A2, B2], p)
            if bad:
                assert (r_dim, inv_cnt) == (1, (p - 1) * p), (p, d, r_dim, inv_cnt)
            else:
                assert (r_dim, inv_cnt) == (0, (p - 1) ** 2), (p, d, r_dim, inv_cnt)
            # P4
            r_dim, inv_cnt = invertibility_radical_dim([A2, B2, C2], p)
            if bad:
                assert (r_dim, inv_cnt) == (2, (p - 1) * (p ** 2)), (p, d, r_dim, inv_cnt)
            else:
                assert (r_dim, inv_cnt) == (1, ((p - 1) ** 2) * p), (p, d, r_dim, inv_cnt)
            # C4 (p <= 5 for fast exact enumeration: 5^4 = 625)
            if p <= 5:
                r_dim, inv_cnt = invertibility_radical_dim([A2, B2, C2, D2], p)
                if bad:
                    assert (r_dim, inv_cnt) == (1, (p ** 3) * (p - 1)), (p, d, r_dim, inv_cnt)
                else:
                    assert (r_dim, inv_cnt) == (0, p * (p - 1) * (p * p - 1)), (p, d, r_dim, inv_cnt)

    # Tensor-square (N=2) exact verification over F_2 (and F_3 for 2K2)
    G_2K2 = [A1, B1]
    L_2K2_2 = [A2, B2_mat(2)]
    assert invertibility_radical_dim([mat_kron(X, Y) for X in G_2K2 for Y in G_2K2], 2) == (0, 1)
    assert invertibility_radical_dim([mat_kron(X, Y) for X in L_2K2_2 for Y in L_2K2_2], 2) == (3, 8)
    L_2K2_3 = [A2, B2_mat(3)]
    assert invertibility_radical_dim([mat_kron(X, Y) for X in G_2K2 for Y in G_2K2], 3) == (0, 16)
    assert invertibility_radical_dim([mat_kron(X, Y) for X in L_2K2_3 for Y in L_2K2_3], 3) == (3, 54)

    G_P4 = [A1, B1, C1]
    L_P4_2 = [A2, B2_mat(2), C2]
    assert invertibility_radical_dim([mat_kron(X, Y) for X in G_P4 for Y in G_P4], 2) == (5, 32)
    assert invertibility_radical_dim([mat_kron(X, Y) for X in L_P4_2 for Y in L_P4_2], 2) == (8, 256)

    # C4 tensor square (N=2) over F_2: verify N(n_{C4}^{\otimes 2}) = {0} directly
    # using the block-diagonal partial-transpose identification Y -> diag(Y, Y^{T1}, Y^{T2}, Y^T)
    def det_mod2_mat(M):
        rows = [sum((M[i][j] & 1) << j for j in range(len(M))) for i in range(len(M))]
        return rank_mod2_bits(rows) == len(M)

    def pt1(M):
        res = [[0] * 4 for _ in range(4)]
        for i1 in range(2):
            for j1 in range(2):
                for i2 in range(2):
                    for j2 in range(2):
                        res[2 * j1 + i2][2 * i1 + j2] = M[2 * i1 + i2][2 * j1 + j2]
        return res

    good_c4_sq = set()
    for x in range(1 << 16):
        M = [[(x >> (4 * i + j)) & 1 for j in range(4)] for i in range(4)]
        if det_mod2_mat(M) and det_mod2_mat(pt1(M)):
            good_c4_sq.add(x)
    assert len(good_c4_sq) == 10080
    x0 = next(iter(good_c4_sq))
    rad_c4_sq = [x ^ x0 for x in good_c4_sq if all((g ^ (x ^ x0)) in good_c4_sq for g in good_c4_sq)]
    assert rad_c4_sq == [0]  # dim N(n_{C4}^{\otimes 2}) == 0!

    # Check the universal GL_2 span identities over Z (used in Theorem 4 for C_4)
    I2 = [[1, 0], [0, 1]]
    U12 = [[1, 1], [0, 1]]
    U21 = [[1, 0], [1, 1]]
    S = [[0, 1], [1, 0]]
    W1 = [[1, 1], [1, 0]]
    W2 = [[0, 1], [1, 1]]
    for M in (I2, U12, U21, S, W1, W2):
        assert abs(det_exact(M)) == 1
    assert mat_add(U12, I2, -1) == [[0, 1], [0, 0]]
    assert mat_add(U21, I2, -1) == [[0, 0], [1, 0]]
    assert mat_add(W1, S, -1) == [[1, 0], [0, 0]]
    assert mat_add(W2, S, -1) == [[0, 0], [0, 1]]

    print("      PASSED (2K_2, P_4, C_4 families, bad loci, N=1 & N=2 radicals, GL_2 span)")


# =====================================================================
# 4. Direct-Sum Lift to H + 2K_2
# =====================================================================

def verify_direct_sum_lift():
    print("[4/5] Verifying direct-sum lift to H + 2K_2 (3K_2 at N=1,2 and P_4 + 2K_2 at N=1)...")
    J2 = E_skew(2, 0, 1)
    Z2 = [[0, 0], [0, 0]]
    Z4 = [[0] * 4 for _ in range(4)]
    A1 = E_skew(4, 0, 1)
    B1 = E_skew(4, 2, 3)
    A2 = mat_add(A1, B1)
    B2_2 = mat_add(E_skew(4, 0, 2), E_skew(4, 0, 1), 2)

    # 3K_2 = K_2 + 2K_2
    G_3K2 = [mat_blk_diag(J2, Z4), mat_blk_diag(Z2, A1), mat_blk_diag(Z2, B1)]
    L_3K2 = [mat_blk_diag(J2, Z4), mat_blk_diag(Z2, A2), mat_blk_diag(Z2, B2_2)]
    for sl in (G_3K2, L_3K2):
        F1, F2, F3 = flattenings_from_slices(sl)
        assert smith_normal_form_diag(F1) == [1] * 6
        assert smith_normal_form_diag(F3) == [1] * 3

    # N = 1 over F_2: 1 vs 2
    assert len(invertible_slice_set(G_3K2, 2)) == 1
    assert len(invertible_slice_set(L_3K2, 2)) == 2
    # N = 2 over F_2: 1 vs 32
    G_3K2_sq = [mat_kron(X, Y) for X in G_3K2 for Y in G_3K2]
    L_3K2_sq = [mat_kron(X, Y) for X in L_3K2 for Y in L_3K2]
    assert len(invertible_slice_set(G_3K2_sq, 2)) == 1
    assert len(invertible_slice_set(L_3K2_sq, 2)) == 32

    # P_4 + 2K_2 at N = 1 over F_2 and F_3:
    # inv(P_4) = (p-1)^2 * p, inv(2K_2) = (p-1)^2, inv(L(p)) = (p-1) * p
    P4_slices = [E_skew(4, 0, 1), E_skew(4, 2, 3), E_skew(4, 1, 3)]
    for p in [2, 3]:
        B2_p = mat_add(E_skew(4, 0, 2), E_skew(4, 0, 1), p)
        G_lift = [mat_blk_diag(S, Z4) for S in P4_slices] + [mat_blk_diag(Z4, A1), mat_blk_diag(Z4, B1)]
        L_lift = [mat_blk_diag(S, Z4) for S in P4_slices] + [mat_blk_diag(Z4, A2), mat_blk_diag(Z4, B2_p)]
        assert len(invertible_slice_set(G_lift, p)) == ((p - 1) ** 4) * p
        assert len(invertible_slice_set(L_lift, p)) == ((p - 1) ** 3) * (p ** 2)

    print("      PASSED (3K_2 N=1,2: 1 vs 2 and 1 vs 32; P_4+2K_2 N=1 mod 2,3)")


# =====================================================================
# 5. Explicit C_5 Family & All 124 Non-Threshold Graphs on |V| <= 6
# =====================================================================

def find_all_bad_orderings(n, edges):
    eset = set(edges)
    out = []
    for sub in combinations(range(n), 4):
        sub_e = [(i, j) for i in range(4) for j in range(i + 1, 4) if (sub[i], sub[j]) in eset]
        degs = [0] * 4
        for u, v in sub_e:
            degs[u] += 1
            degs[v] += 1
        ds = tuple(sorted(degs))
        if ds == (1, 1, 1, 1):
            e1, e2 = sub_e
            for (a, b), (c, d) in [(e1, e2), (e2, e1)]:
                out.append(("2K2", [sub[a], sub[b], sub[c], sub[d]]))
                out.append(("2K2", [sub[b], sub[a], sub[c], sub[d]]))
        elif ds == (1, 1, 2, 2):
            adj = {i: [] for i in range(4)}
            for u, v in sub_e:
                adj[u].append(v)
                adj[v].append(u)
            ends = [i for i in range(4) if degs[i] == 1]
            for a in ends:
                b = adj[a][0]
                c = [x for x in adj[b] if x != a][0]
                d = [x for x in adj[c] if x != b][0]
                out.append(("P4", [sub[a], sub[b], sub[d], sub[c]]))
        elif ds == (2, 2, 2, 2):
            adj = {i: [] for i in range(4)}
            for u, v in sub_e:
                adj[u].append(v)
                adj[v].append(u)
            for a in range(4):
                for b in adj[a]:
                    c = [x for x in adj[b] if x != a][0]
                    d = [x for x in adj[c] if x != b][0]
                    out.append(("C4", [sub[a], sub[b], sub[d], sub[c]]))
    return out


def saturate_mod2(rows_frac):
    """Exact 2-saturation of a lattice whose denominators are powers of 2."""
    N = len(rows_frac[0])
    B = []
    for row in rows_frac:
        den = 1
        for x in row:
            den = den * x.denominator // gcd(den, x.denominator)
        B.append([int(x * den) for x in row])
    while True:
        m = len(B)
        A = [[B[j][i] & 1 for j in range(m)] for i in range(N)]
        r = 0
        pivs = []
        for col in range(m):
            piv = None
            for i in range(r, N):
                if A[i][col]:
                    piv = i
                    break
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            for i in range(N):
                if i != r and A[i][col]:
                    A[i] = [A[i][j] ^ A[r][j] for j in range(m)]
            pivs.append(col)
            r += 1
        if r == m:
            break
        free = next(c for c in range(m) if c not in pivs)
        v = [0] * m
        v[free] = 1
        for i, pc in enumerate(pivs):
            v[pc] = A[i][free]
        B[free] = [sum(v[j] * B[j][col] for j in range(m)) // 2 for col in range(N)]
    return B


def rank_dist_mod2_fast(basis_vecs, n, pairs):
    m = len(basis_vecs)
    mats = []
    for v in basis_vecs:
        rows = [0] * n
        for k, (i, j) in enumerate(pairs):
            if v[k] & 1:
                rows[i] |= (1 << j)
                rows[j] |= (1 << i)
        mats.append(rows)
    cur = [0] * n
    cnt = Counter()
    cnt[0] = 1
    prev_gray = 0
    for step in range(1, 1 << m):
        gray = step ^ (step >> 1)
        bit = (gray ^ prev_gray).bit_length() - 1
        prev_gray = gray
        mb = mats[bit]
        for i in range(n):
            cur[i] ^= mb[i]
        cnt[rank_mod2_bits(cur)] += 1
    return dict(sorted(cnt.items()))


def is_concise_mod2(basis_vecs, n, pairs):
    rows = [0] * n
    for s, v in enumerate(basis_vecs):
        off = s * n
        for k, (i, j) in enumerate(pairs):
            if v[k] & 1:
                rows[i] |= (1 << (off + j))
                rows[j] |= (1 << (off + i))
    return rank_mod2_bits(rows) == n


def verify_c5_and_all_non_threshold_up_to_6(graphs_by_n):
    print("[5/5] Verifying explicit C_5 family and all 124 non-threshold graphs on |V| <= 6...")

    # Explicit C_5 family (cycle 1-2-4-3-5-1, edges 01, 23, 13, 04, 24)
    G_C5 = [E_skew(5, 0, 1), E_skew(5, 2, 3), E_skew(5, 1, 3), E_skew(5, 0, 4), E_skew(5, 2, 4)]
    for d in [1, 2, 3, 5]:
        L_C5 = [
            mat_add(E_skew(5, 0, 1), E_skew(5, 2, 3)),
            mat_add(E_skew(5, 0, 2), E_skew(5, 0, 1), d),
            E_skew(5, 1, 2),
            E_skew(5, 3, 4),
            E_skew(5, 0, 4),
        ]
        P = [
            [d, 0, 0, 0, 0],
            [0, 1, 0, 1, 0],
            [0, 0, 0, -d, 0],
            [-1, 0, 1, 0, 0],
            [0, 0, 0, 0, 1],
        ]
        assert det_exact(P) == d * d
        PT = mat_trans(P)
        assert mat_mul(PT, mat_mul(L_C5[0], P)) == mat_add([[d * x for x in r] for r in G_C5[0]], G_C5[1], d)
        assert mat_mul(PT, mat_mul(L_C5[1], P)) == [[d * d * x for x in r] for r in G_C5[0]]
        assert mat_mul(PT, mat_mul(L_C5[2], P)) == [[-d * x for x in r] for r in G_C5[2]]
        assert mat_mul(PT, mat_mul(L_C5[3], P)) == mat_add(G_C5[4], G_C5[3], -1)
        assert mat_mul(PT, mat_mul(L_C5[4], P)) == [[d * x for x in r] for r in G_C5[3]]
        F1, F2, F3 = flattenings_from_slices(L_C5)
        assert smith_normal_form_diag(F1) == [1] * 5
        assert smith_normal_form_diag(F2) == [1] * 5
        assert smith_normal_form_diag(F3) == [1] * 5

    # Check C_5 rank distributions mod 2 and mod 3
    for p, exp_g, exp_l in [
        (2, {0: 1, 2: 10, 4: 21}, {0: 1, 2: 7, 4: 24}),
        (3, {0: 1, 2: 30, 4: 212}, {0: 1, 2: 20, 4: 222}),
    ]:
        L_C5_p = [
            mat_add(E_skew(5, 0, 1), E_skew(5, 2, 3)),
            mat_add(E_skew(5, 0, 2), E_skew(5, 0, 1), p),
            E_skew(5, 1, 2),
            E_skew(5, 3, 4),
            E_skew(5, 0, 4),
        ]
        cG, cL = Counter(), Counter()
        for coeffs in product(range(p), repeat=5):
            MG = [[sum(coeffs[k] * G_C5[k][i][j] for k in range(5)) % p for j in range(5)] for i in range(5)]
            ML = [[sum(coeffs[k] * L_C5_p[k][i][j] for k in range(5)) % p for j in range(5)] for i in range(5)]
            cG[rank_mod_p(MG, p)] += 1
            cL[rank_mod_p(ML, p)] += 1
        assert dict(sorted(cG.items())) == exp_g
        assert dict(sorted(cL.items())) == exp_l

    # Exhaustive check of all non-threshold graphs with delta >= 1 on |V| <= 6
    P2 = [[2, 0, 0, 0], [0, 1, 0, 1], [0, 0, 0, -2], [-1, 0, 1, 0]]
    P2inv = inv_mat_frac(P2)

    expected_counts = {
        1: (0, 0),
        2: (1, 0),
        3: (2, 0),
        4: (4, 3),
        5: (8, 15),
        6: (16, 106),
    }

    total_thresh = 0
    total_nonthresh = 0
    for n in range(1, 7):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        thresh = 0
        nonthresh = 0
        separated = 0
        for g in graphs_by_n[n]:
            if len({u for e in g for u in e}) < n:
                continue
            cands = find_all_bad_orderings(n, g)
            if not cands:
                thresh += 1
                continue
            nonthresh += 1
            ok = False
            for _, order4 in cands:
                rem = [v for v in range(n) if v not in order4]
                perm = order4 + rem
                invp = [0] * n
                for i, v in enumerate(perm):
                    invp[v] = i
                re = [tuple(sorted((invp[u], invp[v]))) for u, v in g]
                G_vecs = [[1 if pairs[k] == e else 0 for k in range(len(pairs))] for e in re]
                gm = [[Fraction(0)] * n for _ in range(n)]
                for i in range(4):
                    for j in range(4):
                        gm[i][j] = P2inv[i][j]
                for i in range(4, n):
                    gm[i][i] = Fraction(1)
                L_frac = [
                    [gm[u][a] * gm[v][b] - gm[v][a] * gm[u][b] for a, b in pairs]
                    for u, v in re
                ]
                L_vecs = saturate_mod2(L_frac)
                if not is_concise_mod2(L_vecs, n, pairs):
                    continue
                if rank_dist_mod2_fast(G_vecs, n, pairs) != rank_dist_mod2_fast(L_vecs, n, pairs):
                    # Also verify exact integer SNF of all three flattenings over Z!
                    L_slices = []
                    for vec in L_vecs:
                        M = [[0] * n for _ in range(n)]
                        for k, (a, b) in enumerate(pairs):
                            M[a][b] = vec[k]
                            M[b][a] = -vec[k]
                        L_slices.append(M)
                    F1, F2, F3 = flattenings_from_slices(L_slices)
                    assert smith_normal_form_diag(F1) == [1] * n
                    assert smith_normal_form_diag(F2) == [1] * n
                    assert smith_normal_form_diag(F3) == [1] * len(re)
                    ok = True
                    break
            assert ok, (n, g)
            separated += 1
        assert (thresh, nonthresh) == expected_counts[n], (n, thresh, nonthresh)
        assert separated == nonthresh
        total_thresh += thresh
        total_nonthresh += nonthresh
        print(f"      n={n}: threshold={thresh:2d}, non-threshold={nonthresh:3d}, primal SNF-trivial separated={separated}/{nonthresh}")

    assert total_thresh == 31 and total_nonthresh == 124
    print(f"      PASSED (C_5 family + all {total_nonthresh}/{total_nonthresh} non-threshold graphs on |V|<=6)")


def main():
    t0 = time.time()
    verify_witness_1()
    graphs_by_n = all_graphs_up_to(6)
    verify_universal_snf_triviality(graphs_by_n)
    verify_minimal_non_threshold_families()
    verify_direct_sum_lift()
    verify_c5_and_all_non_threshold_up_to_6(graphs_by_n)
    dt = time.time() - t0
    print(f"\nALL PAPER 4 CHECKS PASSED in {dt:.2f}s (zero external dependencies).")


if __name__ == "__main__":
    main()
