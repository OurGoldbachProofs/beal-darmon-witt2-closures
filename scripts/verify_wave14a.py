#!/usr/bin/env python3
"""Self-contained pure Python 3 stdlib deterministic verifier for Wave 14A:
1. 768-bit outward-rounded interval arithmetic certificates for Beal pure-power
   tower collapse: tow_4(331) [M=42], tow_4(320) [M=12], tow_3(556) / tow_2(557) [M=1].
2. Exact Cauchy-beta matrix rank & evaluation-surjectivity checks (24 instances
   including zero-carry point x=3, y=1 mod 13).
3. Exact Sylvester resultant geometric basepoint-freeness checks over F_p_bar
   via fraction-free Bareiss elimination in F_p[y0] (4/4 cases, pure stdlib).
4. Pasten Dec 2026 Prime 4th-Moment inequalities & A5 char-p degree threshold.
5. CM Jacobian J = Jac(X^2 - X + Y^5 = 0) Frobenius 5th-power discriminants
   (l = 11, 31, 41), Lagrange inversion, p = 2, 3 formal-log images (512 / 81)
   and exact residue tables, plus p >= 7 exact floor identity.
Zero external dependencies, zero floats, zero timestamps, 100% deterministic.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial, gcd, isqrt, prod

# =============================================================================
# PART 1: 768-bit Outward-Rounded Interval Arithmetic & Tower Collapse (Front 1)
# =============================================================================

S = 1 << 768
assert 3**501 > 3 * S and (1 << 151) * factorial(151) > 2 * S


def up(x: int, y: int) -> int:
    return -(-x // y)


class Interval:
    __slots__ = ("a", "b")

    def __init__(self, x, y=None):
        if y is None:
            t = F(x) * S
            self.a, self.b = t.__floor__(), t.__ceil__()
        else:
            self.a, self.b = x, y
        assert self.a <= self.b

    def __add__(self, other):
        o = iv(other)
        return Interval(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.b, -self.a)

    def __sub__(self, other):
        return self + (-iv(other))

    def __rsub__(self, other):
        return iv(other) + (-self)

    def __mul__(self, other):
        o = iv(other)
        z = [a * b for a in (self.a, self.b) for b in (o.a, o.b)]
        return Interval(min(z) // S, up(max(z), S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = iv(other)
        assert o.a > 0
        return self * Interval(S * S // o.b, up(S * S, o.a))

    def __rtruediv__(self, other):
        return iv(other) / self

    def sqrt(self):
        return Interval(isqrt(self.a * S), isqrt(self.b * S) + 1)

    def floor(self) -> int:
        assert self.a // S == self.b // S
        return self.a // S

    def ceil(self) -> int:
        return -(-self).floor()

    def __lt__(self, other) -> bool:
        return self.b < iv(other).a


def iv(x) -> Interval:
    return x if isinstance(x, Interval) else Interval(x)


def log_small(x: Interval) -> Interval:
    assert S <= x.a <= x.b <= 2 * S
    t = (x - 1) / (x + 1)
    u = t * t
    z = iv(0)
    for j in reversed(range(250)):
        z = z * u + F(2, 2 * j + 1)
    return t * z + Interval(-1, 1)


LN2 = log_small(Interval(2))


def log_iv(x) -> Interval:
    def point(v: int) -> Interval:
        h = v.bit_length() - 1
        return (h - 768) * LN2 + log_small(Interval(F(v, 1 << h)))

    x = iv(x)
    return Interval(point(x.a).a, point(x.b).b)


def exp_small(x: Interval) -> Interval:
    assert 0 <= x.a <= x.b <= S // 2
    z = Interval(1)
    for j in range(150, 0, -1):
        z = 1 + x * z / j
    return z + Interval(0, 1)


def verify_tower_params(M: int) -> None:
    large = M == 1
    rho = F(9, 20) if large else F(1, 10 * M)
    zeta = F(1, 50 * M)
    gam = 1 / (40000 * (1 + 4 * rho))
    a = rho * gam / 4
    beta = a / 16
    kap = 10000 / beta
    lam = F(1, 1024)
    v = F(1)
    j = 0
    while v * lam < kap + 1:
        v *= F(17, 16)
        j += 1
    assert v * lam * F(16, 17) < kap + 1 <= v * lam
    cd = (32 / a) ** 4
    c0 = beta * lam / 10000
    t = c0 / (100 * (1005 + v))
    G = 2 * v
    sa = G + F(101, 100)
    al = Interval(1 + t * t).sqrt()
    mt = Interval(G * G + t * t).sqrt()
    am = Interval(F(101, 100) ** 2 + t * t).sqrt()
    gap = (al - 1 + mt - G) / 2
    w = gap + sa
    assert al - 1 + v * (mt - G) < 5 * gap and al + F(1, 100) - am < gap / 10
    assert iv(t * t / 6) < gap < iv(t * t / 2) and 100 * gap < c0
    alpha = 1 / (2 + 80 / zeta)
    lc = 1 + w * log_iv(3 / (exp_small(LN2 * alpha) - 1))
    Bcrit = (lc + mt + sa * log_iv(cd) + (2 * w + gap) * LN2) / (85 * gap)
    B = Bcrit.floor() + 1
    assert iv(B - 1) < Bcrit < iv(B)
    assert 2 * LN2 < beta * lam * B / 4 and G * log_iv(cd) + mt < 19 * c0 * B
    L = v * B / 8
    cs = 90 * 16 * 96 / (iv(F(17, 16)).sqrt() - 1)
    R = max(
        10**6 + 1,
        48,
        16,
        4,
        192**2,
        2160 * 2 * 16 * 96,
        1 / gam,
        1 / a,
        1 / beta,
        cd,
        1024,
        kap,
        v,
        1 / zeta,
    )
    assert R < 2**152 and cs < 2**23 and 2**210 < B < 2**310
    assert 2**45 < v < 2**56 and 2**180 < L < 2**370 and log_iv(L) < (L - B // 8 - 1) / 32 - 512
    Pcrit = (L / 32 + log_iv(cs * 4 * (F(1, 2**512) + 20 * F(17, 16)) / (gam * zeta))) / LN2
    P = Pcrit.ceil()
    assert iv(P - 1) < Pcrit < iv(P) and L / 32 < P < L / 20
    assert 2**200 < P < 2**370
    assert iv(P - 1) * LN2 < L / 32 + log_iv(cs * 80 * F(17, 16) / (gam * zeta))
    assert 100 * M * (4096 * M + 3) < 2**40
    assert 96 * (2 + 32 / a) * (2 + 48) + 24 * 8 * 16 * 96 * 192**2 + 32 < R**10 / 2
    assert 3 * (2**18) + 2 + 3 * 2**18 + 16 + 3 < F(2**100, 1000 * M)
    assert 2**200 > 100 * R and 7 < (1 - F(9, 4096)) * 2**100 / M
    assert 1 - rho * (1 + F(3, 1024 if large else 2)) - F(1, 2**100) > F(51, 100)
    loss = F(9, 2) * rho if not large else rho * (1 + F(10, 1024))
    assert loss + (F(3, 2**100) if large else F(3, 4096 * M)) + F(1, 1000 * M) + zeta < F(49, 100 * M)
    r_min = F(1021, 2048) if large else F(1, 2 * M) - F(3, 4096 * M)
    assert r_min - F(3, 10**7) > F(49, 100 * M)
    Lg = log_iv(48 / rho)
    if large:
        n = 64 * ((LN2 + 6 * (P * LN2 + Lg)) / 64).ceil()
        assert 4 * P < n < 5 * P
        X = n * B
        ht_top = 576 * X + 1
        cnt_top = 1445 * X
        assert ht_top.bit_length() == 556
        assert cnt_top.bit_length() == 557
        print(f"M={M} j={j} B={B} P={P}")
        print(f"  n={n}")
        print(f"  X={X}")
        print(f"  height tow2_top={ht_top} tow3_top={ht_top.bit_length()}")
        print(f"  count  tow1_top={cnt_top} tow2_top={cnt_top.bit_length()}")
    else:
        assert Lg < 16
        ht_top = 2 * P + (577 * B).bit_length()
        cnt_top = 2 * P + (1445 * B).bit_length()
        expected_next = 331 if M == 42 else 320
        assert ht_top.bit_length() == expected_next
        assert cnt_top.bit_length() == expected_next
        print(f"M={M} j={j} B={B} P={P}")
        print(f"  height tow3_top={ht_top} tow4_top={ht_top.bit_length()}")
        print(f"  count  tow2_top={cnt_top} tow3_top={cnt_top.bit_length()}")
    assert iv(399) < LN2 * 576 and iv(1001) < LN2 * 1445
    assert iv(F(693, 1000)) < LN2 < iv(F(7, 10))
    assert iv(F(1, 48)) < log_iv(F(17, 16))
    assert iv(F(1, 48)) < iv(F(17, 16)).sqrt() - 1


# =============================================================================
# PART 2: Exact Cauchy-Beta Matrix Rank & Zero-Carry Basepoint Check
# =============================================================================


def rank_mod_p(rows: list[list[int]], p: int) -> int:
    a = [row[:] for row in rows]
    if not a:
        return 0
    r = 0
    ncols = len(a[0])
    for j in range(ncols):
        k = next((k for k in range(r, len(a)) if a[k][j] % p), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        inv = pow(a[r][j], -1, p)
        for k in range(r + 1, len(a)):
            if a[k][j] % p == 0:
                continue
            z = a[k][j] * inv
            a[k] = [(v - z * w) % p for v, w in zip(a[k], a[r])]
        r += 1
    return r


def verify_cauchy_beta_instance(p: int, ds: tuple[int, int, int]) -> int:
    A, B, C = [p - (p + d - 1) // d for d in ds]
    D = A + B + C - 2 * p
    r = D // 2
    if r < 1:
        return 0
    carry = [0] + [(comb(p, k) * ((-1) ** (p - k)) // p) % p for k in range(1, C)]
    assert all(carry[k] * k % p == 1 for k in range(1, C))
    for s in (r, r + 1):
        rows = [
            [
                (comb(A, j - i) * ((-1) ** (A - (j - i)))) % p if 0 <= j - i <= A else 0
                for i in range(C - s + 1)
            ]
            + [(-carry[j - i]) % p if j >= i else 0 for i in range(D - s + 1)]
            for j in range(C)
        ]
        assert rank_mod_p(rows, p) == C
        if s == r:
            na = C - s + 1
            nb = D - s + 1
            for x in range(1, min(p - 1, 8)):
                ev = [
                    [pow(x + 1, i, p) for i in range(na)] + [0] * nb,
                    [0] * na + [pow(x + 1, i, p) for i in range(nb)],
                ]
                assert rank_mod_p(rows + ev, p) == C + 2
    return 1


# =============================================================================
# PART 3: Pure-Stdlib Exact Sylvester Resultant over F_p[y0] (Basepoint-Freeness)
# =============================================================================


def poly_trim(a: list[int], p: int) -> list[int]:
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_add(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_sub(a: list[int], b: list[int], p: int) -> list[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_neg(a: list[int], p: int) -> list[int]:
    return [(-c) % p for c in a]


def poly_mul(a: list[int], b: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, va in enumerate(a):
        if va:
            for j, vb in enumerate(b):
                if vb:
                    out[i + j] = (out[i + j] + va * vb) % p
    return poly_trim(out, p)


def poly_divmod(a: list[int], b: list[int], p: int) -> tuple[list[int], list[int]]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    assert b
    if len(a) < len(b):
        return [], a
    inv_lb = pow(b[-1], -1, p)
    rem = a[:]
    q = [0] * (len(a) - len(b) + 1)
    db = len(b) - 1
    while len(rem) >= len(b):
        shift = len(rem) - len(b)
        coef = (rem[-1] * inv_lb) % p
        q[shift] = coef
        for i in range(db + 1):
            rem[shift + i] = (rem[shift + i] - coef * b[i]) % p
        while rem and rem[-1] == 0:
            rem.pop()
    return poly_trim(q, p), rem


def poly_exact_div(a: list[int], b: list[int], p: int) -> list[int]:
    q, r = poly_divmod(a, b, p)
    assert not r, "Exact polynomial division failed in Bareiss"
    return q


def poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    if a:
        inv = pow(a[-1], -1, p)
        a = [(c * inv) % p for c in a]
    return a


def strip_0_and_minus1(g: list[int], p: int) -> list[int]:
    g = poly_trim(g, p)
    for fac in ([0, 1], [1, 1]):
        while len(g) > 1:
            q, r = poly_divmod(g, fac, p)
            if not r:
                g = q
            else:
                break
    if g:
        inv = pow(g[-1], -1, p)
        g = [(c * inv) % p for c in g]
    return g


def bareiss_det_poly(mat: list[list[list[int]]], p: int) -> list[int]:
    """Exact fraction-free Bareiss determinant over F_p[y0]."""
    n = len(mat)
    if n == 0:
        return [1]
    M = [[poly_trim(entry, p) for entry in row] for row in mat]
    sign = 1
    prev_piv = [1]
    for k in range(n - 1):
        piv_row = next((r for r in range(k, n) if M[r][k]), -1)
        if piv_row == -1:
            return []
        if piv_row != k:
            M[k], M[piv_row] = M[piv_row], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = poly_sub(poly_mul(piv, M[i][j], p), poly_mul(M[i][k], M[k][j], p), p)
                M[i][j] = poly_exact_div(num, prev_piv, p)
            M[i][k] = []
        prev_piv = piv
    res = M[n - 1][n - 1]
    return poly_neg(res, p) if sign < 0 else res


def sylvester_resultant_y1(f_coeffs: list[list[int]], g_coeffs: list[list[int]], p: int) -> list[int]:
    """Resultant in y1 of f, g in F_p[y0][y1], represented as lists of F_p[y0] coeffs."""
    while f_coeffs and not f_coeffs[-1]:
        f_coeffs = f_coeffs[:-1]
    while g_coeffs and not g_coeffs[-1]:
        g_coeffs = g_coeffs[:-1]
    df = len(f_coeffs) - 1
    dg = len(g_coeffs) - 1
    if df < 0 or dg < 0:
        return []
    if df == 0:
        res = [1]
        for _ in range(dg):
            res = poly_mul(res, f_coeffs[0], p)
        return res
    if dg == 0:
        res = [1]
        for _ in range(df):
            res = poly_mul(res, g_coeffs[0], p)
        return res
    n = df + dg
    mat = [[[] for _ in range(n)] for _ in range(n)]
    # Leading coeff first in standard Sylvester matrix
    f_rev = list(reversed(f_coeffs))
    g_rev = list(reversed(g_coeffs))
    for r in range(dg):
        for c, coef in enumerate(f_rev):
            mat[r][r + c] = coef
    for r in range(df):
        for c, coef in enumerate(g_rev):
            mat[dg + r][r + c] = coef
    return bareiss_det_poly(mat, p)


def verify_witt2_sylvester_case(p: int, T0: int, R0: int, h: int, d_triple: tuple[int, int, int]) -> None:
    d1, d2, d3 = d_triple
    basis = []
    for I_idx in range(R0 + 1):
        for J_idx in range(R0 - I_idx + 1):
            deg0 = (T0 - I_idx - J_idx) * p
            if deg0 < 0:
                continue
            for i in range(deg0 + 1):
                j = deg0 - i
                basis.append((i, j, I_idx, J_idx))
    surv12 = [
        idx
        for idx, (i, j, I_idx, J_idx) in enumerate(basis)
        if d1 * i + p * (d1 - 1) * I_idx >= d1 * h * p
        and d2 * j + p * (d2 - 1) * J_idx >= d2 * h * p
    ]
    c_poly = [0] * (p + 1)
    for k in range(1, p):
        sign = -1 if ((p - k) % 2 == 1) else 1
        val = (-(sign * (comb(p, k) // p))) % p
        if val:
            c_poly[k] = val
    c_pows = [[1]]
    for _ in range(1, R0 + 1):
        c_pows.append(poly_mul(c_pows[-1], c_poly, p))

    bad3_idx = {}
    bad3_list = []
    for A_idx in range(R0 + 1):
        for B_idx in range(R0 - A_idx + 1):
            deg0 = (T0 - A_idx - B_idx) * p
            if deg0 < 0:
                continue
            for a in range(deg0 + 1):
                if d3 * a + p * (d3 - 1) * A_idx < d3 * h * p:
                    bad3_idx[(a, A_idx, B_idx)] = len(bad3_list)
                    bad3_list.append((a, A_idx, B_idx))

    n_cols, n_rows = len(surv12), len(bad3_list)
    rows = [[0] * n_cols for _ in range(n_rows)]
    for col_idx, b_idx in enumerate(surv12):
        i, j, I_idx, J_idx = basis[b_idx]
        zm_poly = [0] * (i + 1)
        for k in range(i + 1):
            val = comb(i, k) % p
            if val:
                if (i - k) % 2 == 1:
                    val = (p - val) % p
                zm_poly[k] = val
        for A_idx in range(I_idx + 1):
            for u in range(I_idx - A_idx + 1):
                r_exp = I_idx - A_idx - u
                B_idx = J_idx + u
                mc = (comb(I_idx, A_idx) * comb(I_idx - A_idx, u)) % p
                if u % 2 == 1:
                    mc = (p - mc) % p
                if mc == 0:
                    continue
                prod_p = poly_mul(zm_poly, c_pows[r_exp], p)
                for a, coeff in enumerate(prod_p):
                    if coeff:
                        r_idx = bad3_idx.get((a, A_idx, B_idx))
                        if r_idx is not None:
                            rows[r_idx][col_idx] = (rows[r_idx][col_idx] + mc * coeff) % p

    piv_cols = []
    piv_row_for_col = {}
    r_cur = 0
    for c in range(n_cols):
        if r_cur >= n_rows:
            break
        piv = next((r for r in range(r_cur, n_rows) if rows[r][c] != 0), -1)
        if piv == -1:
            continue
        rows[r_cur], rows[piv] = rows[piv], rows[r_cur]
        inv = pow(rows[r_cur][c], p - 2, p)
        row_p = rows[r_cur]
        if inv != 1:
            for k in range(c, n_cols):
                if row_p[k]:
                    row_p[k] = (row_p[k] * inv) % p
        for r in range(n_rows):
            if r != r_cur and rows[r][c] != 0:
                fac = rows[r][c]
                rr = rows[r]
                for k in range(c, n_cols):
                    if row_p[k]:
                        rr[k] = (rr[k] - fac * row_p[k]) % p
        piv_cols.append(c)
        piv_row_for_col[c] = r_cur
        r_cur += 1

    piv_set = set(piv_cols)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    dimK = len(free_cols)

    # Represent each g_k(y0, y1) as list[list[int]] indexed by y1-power
    polys_y1: list[list[list[int]]] = []
    for fc in free_cols:
        terms: dict[tuple[int, int], int] = {}
        vec = [(surv12[fc], 1)]
        for pc in piv_cols:
            val = rows[piv_row_for_col[pc]][fc]
            if val:
                vec.append((surv12[pc], (p - val) % p))
        for b_idx, coeff in vec:
            i, j, I_idx, J_idx = basis[b_idx]
            if I_idx == 0:
                terms[(j, J_idx)] = (terms.get((j, J_idx), 0) + coeff) % p
        nz = {k: v for k, v in terms.items() if v}
        if not nz:
            continue
        max_J = max(J_idx for _, J_idx in nz)
        by_y1: list[list[int]] = []
        for J_cur in range(max_J + 1):
            sub = {j: v for (j, J_idx), v in nz.items() if J_idx == J_cur}
            if not sub:
                by_y1.append([])
            else:
                mj = max(sub)
                arr = [0] * (mj + 1)
                for j, v in sub.items():
                    arr[j] = v
                by_y1.append(poly_trim(arr, p))
        while by_y1 and not by_y1[-1]:
            by_y1.pop()
        if by_y1:
            polys_y1.append(by_y1)

    polys_y1.sort(key=lambda g: len(g) - 1)
    y1_degs = sorted({len(g) - 1 for g in polys_y1})

    # Slice X1 = Y1 = 0: constant term in y1
    f0_list = [g[0] for g in polys_y1 if g[0]]
    assert f0_list
    gcd_f0 = f0_list[0]
    for g0 in f0_list[1:]:
        gcd_f0 = poly_gcd(gcd_f0, g0, p)
    g0_clean = strip_0_and_minus1(gcd_f0, p)
    assert g0_clean == [1], f"Unexpected slice base locus: {g0_clean}"

    # Resultants in y1 over F_p[y0]
    uni_constraints: list[list[int]] = []
    for g in polys_y1:
        if len(g) == 1:
            uni_constraints.append(g[0])
    cands = polys_y1[: min(8, len(polys_y1))]
    for idx_b in range(1, min(6, len(cands))):
        if len(cands[0]) - 1 <= 5 and len(cands[idx_b]) - 1 <= 5:
            rp = sylvester_resultant_y1(cands[0], cands[idx_b], p)
            if rp:
                uni_constraints.append(rp)
    assert uni_constraints
    G_uni = uni_constraints[0]
    for upoly in uni_constraints[1:]:
        G_uni = poly_gcd(G_uni, upoly, p)
    G_strip = strip_0_and_minus1(G_uni, p)
    assert G_strip == [1], f"Unexpected resultant base locus: {G_strip}"
    print(
        f"  Sylvester F_{p}_bar (T0,R0,h)=({T0},{R0},{h}) d={d_triple}: "
        f"dim(K_p)={dimK}, y1-degs={y1_degs}, slice_gcd_deg={len(gcd_f0)-1}, "
        f"stripped_slice=1, stripped_resultant=1 [PASS]"
    )


# =============================================================================
# PART 4 & 5: Pasten Prime 4th-Moment, A5 Threshold & CM Jacobian Verification
# =============================================================================


def frob_disc5(ell: int) -> tuple[int, int, int]:
    def chi(t: int) -> int:
        return (pow(t, (ell - 1) // 2, ell) + 1) % ell - 1

    h = next(j for j in range(2, ell) if chi(j) < 0)
    a = -sum(chi(1 - 4 * pow(x, 5, ell)) for x in range(ell))
    t = 0
    for x in range(ell):
        for y in range(ell):
            u, v = 1, 0
            for _ in range(5):
                u, v = (x * u + y * v * h) % ell, (x * v + y * u) % ell
            t -= chi((1 - 4 * u) ** 2 - h * (4 * v) ** 2)
    b = (a * a - t) // 2
    S_pow = [4, a, t, a * t - b * a + 3 * ell * a]
    while len(S_pow) <= 30:
        S_pow.append(a * S_pow[-1] - b * S_pow[-2] + ell * a * S_pow[-3] - ell * ell * S_pow[-4])
    disc = sum(
        ((-1) ** sum(perm[i] > perm[j] for i in range(4) for j in range(i + 1, 4)))
        * prod(S_pow[5 * (i + perm[i])] for i in range(4))
        for perm in permutations(range(4))
    )
    return a, b, disc


def cm_formal_log_column(p: int, cut: int, terms, j: int) -> tuple[int, ...]:
    out = []
    for series in terms:
        for i in range(5):
            a = sum((F(c, n) * (p ** (n * j // 5)) for n, c in series if (n * j) % 5 == i), F(0))
            a *= p
            modulus = p ** (1 + (cut + 4 - i) // 5)
            out.append((a.numerator * pow(a.denominator, -1, modulus)) % modulus)
    return tuple(out)


def verify_front2_pasten_and_cm() -> None:
    print("=== PART 4: Pasten Dec 2026 Prime 4th-Moment & A5 Threshold ===")
    assert 16 * (37**2) * (2**36) <= 10**16
    assert (F(5, 2) + F(3, 36)) * F(42, 10) + F(38, 37) + F(11, 10) + F(5, 16) < 16
    assert (10**40) * (4**9) < 10**54
    for m in range(36, 200):
        assert F(5, 2) + F(3, m) < F(m + 1, 4)
    print("  16*37^2*2^36 <= 10^16, ratio < 16, 10^40*4^9 < 10^54, A5 rank-drop (m >= 36) [PASS]")

    print("=== PART 5: CM Jacobian J = Jac(X^2 - X + Y^5 = 0) Verification ===")
    g = 0
    for ell in (11, 31):
        a, b, disc = frob_disc5(ell)
        g = gcd(g, disc)
        print(f"  ell={ell}: a={a}, b={b}, disc5={disc}")
    assert g == (2**12) * (3**4) * (5**21) * (11**4)
    a41, b41, d41 = frob_disc5(41)
    assert gcd(g, d41) == g
    print(f"  gcd(disc5(11), disc5(31)) = {g} == 2^12 * 3^4 * 5^21 * 11^4 (ell=41 keeps 11^4) [PASS]")

    # Verify Lagrange inversion coefficients for I_ser: f = t^5 / (1-f)^2
    I_first = [(5 * j + 3, comb(3 * j + 1, j)) for j in range(6)]
    I_second = [(5 * j + 1, -comb(3 * j, j)) for j in range(7)]
    assert I_first == [(3, 1), (8, 4), (13, 21), (18, 120), (23, 715), (28, 4368)]
    assert I_second == [(1, -1), (6, -3), (11, -15), (16, -84), (21, -495), (26, -3003), (31, -18564)]
    F_ser = [[(5 * j + i, comb(2 * j, j)) for j in range(7)] for i in (1, 2)]
    I_ser = [I_first, I_second]
    expected = {
        (2, True): [4],
        (2, False): [2, 3, 4],
        (3, True): [1, 2, 3, 4],
        (3, False): [2, 3, 4],
    }
    for p, cut in [(2, 6), (3, 3)]:
        modulus = [p ** (1 + (cut + 4 - i) // 5) for i in range(5)] * 2
        group = {(0,) * 10}
        for series, j in product([F_ser, I_ser], range(1, cut)):
            b = cm_formal_log_column(p, cut, series, j)
            group = {
                tuple((t + k * u) % m for t, u, m in zip(a, b, modulus))
                for a in group
                for k in range(p * p)
            }
        assert len(group) == (512 if p == 2 else 81)
        print(f"  p={p}, cut={cut}: |im(log)| = {len(group)}")
        for series in [F_ser, I_ser]:
            is_fin = series is F_ser
            for n in (1, 2):
                ok = []
                for r in range(1, 5):
                    divided = [[(j, F(c, p**n)) for j, c in s] for s in series]
                    if cm_formal_log_column(p, cut, divided, 5 * n + r) in group:
                        ok.append(r)
                assert ok == expected[(p, is_fin)]
            label = "finite" if is_fin else "infty"
            print(f"    p={p}, center={label}: exact attaining residues r in {expected[(p, is_fin)]} [PASS]")

    # Exact p >= 7 floor identity
    for e in range(1, 200):
        for p in (7, 11, 13, 17, 19, 23, 29, 31, 41):
            assert (e - 1) // 5 == (F(e, 5) - F(1, p - 1)).__floor__()
    print("  p >= 7 exact floor identity (e-1)//5 == floor(e/5 - 1/(p-1)) for 1 <= e < 200 [PASS]")


def main() -> None:
    print("=== PART 1: 768-bit Outward-Rounded Tower Collapse Certificates ===")
    for M in (42, 12, 1):
        verify_tower_params(M)

    print("=== PART 2: Exact Cauchy-Beta Matrix Rank & Zero-Carry Checks ===")
    assert ((1 + 3**13 - 4**13) // 13) % 13 == 0  # non-mark zero-carry point mod 13
    tests = sum(
        verify_cauchy_beta_instance(p, ds)
        for ds in ((2, 3, 7), (3, 3, 4), (4, 3, 3), (7, 7, 7), (1024, 1024, 1024))
        for p in (13, 17, 29, 41, 101, 137, 173)
    )
    assert tests == 24
    print(f"  Zero-carry witness (x=3, y=1 mod 13) verified; direct Cauchy-beta rank checks = {tests} [PASS]")

    print("=== PART 3: Pure-Stdlib Exact Sylvester Resultant over F_p_bar ===")
    for params in [
        (5, 9, 3, 3, (3, 3, 4)),
        (7, 17, 5, 6, (11, 11, 11)),
        (7, 20, 6, 7, (7, 7, 7)),
        (11, 17, 5, 6, (11, 11, 11)),
    ]:
        verify_witt2_sylvester_case(*params)

    verify_front2_pasten_and_cm()
    print("=== ALL WAVE 14A DETERMINISTIC VERIFICATION SUITES PASSED ===")


if __name__ == "__main__":
    main()
