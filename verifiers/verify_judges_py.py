#!/usr/bin/env python3
"""Independent exact Python audit for the correlated-judges minimax game (v2).

Author: Yassir Essai <yassirarchivist@proton.me> | MIT License.

Implementation notes (independent of the C++ verifier): all arithmetic uses
fractions.Fraction.  Linear systems for LP vertices are solved by Fraction
Gaussian elimination.  The n=3 minimax is recomputed from the kink line of
the endpoint-max function and the maximin from pairwise crossings of the
four corner lines in the nature variable; neither uses the closed forms
except as the values being checked.

Checks: Boros-Prekopa (1989) two-moment bounds, conditional equality
cases and finite LP sharpness checks for n in {3,5,7}; exact n=3 saddle duality, separation iff and
the 9/7 price of determinism on a dense grid plus the (18,21,9,1,2)
attainment; odd-panel quadratic bound and separation from every
deterministic policy for n in {3,5,7,9,11}; negative mutation controls.

Exit code 0 iff drift == 0.
"""

import sys
from fractions import Fraction
from itertools import combinations, product


def binom2(k):
    return Fraction(k * (k - 1), 2)


def moments(w):
    D = sum(w)
    S1 = sum(Fraction(k) * x for k, x in enumerate(w))
    S2 = sum(binom2(k) * x for k, x in enumerate(w))
    return D, S1, S2


def tail(w, r):
    return sum(x for k, x in enumerate(w) if k >= r)


def solve3(rows, rhs):
    """Solve a 3x3 linear system by Fraction Gaussian elimination."""
    a = [list(map(Fraction, rows[i])) + [Fraction(rhs[i])] for i in range(3)]
    for col in range(3):
        piv = None
        for r in range(col, 3):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        a[col], a[piv] = a[piv], a[col]
        pv = a[col][col]
        a[col] = [v / pv for v in a[col]]
        for r in range(3):
            if r != col and a[r][col] != 0:
                f = a[r][col]
                a[r] = [a[r][c] - f * a[col][c] for c in range(4)]
    return [a[i][3] for i in range(3)]


def lp_max_tail(n, r, D, S1, S2):
    best = None
    pts = list(range(n + 1))
    for tri in combinations(pts, 3):
        rows = [[1, 1, 1], list(tri), [binom2(k) for k in tri]]
        sol = solve3(rows, [D, S1, S2])
        if sol is None or any(v < 0 for v in sol):
            continue
        t = sum(v for v, k in zip(sol, tri) if k >= r)
        if best is None or t > best:
            best = t
    return best


def bp_bound(n, r, D, S1, S2):
    D, S1, S2 = Fraction(D), Fraction(S1), Fraction(S2)
    cands = [D]
    if r >= 1:
        cands.append(S1 / r)
    if r >= 2:
        cands.append(S2 / binom2(r))
    for u in range(0, r - 1):
        den = (r - u) * (r - u - 1)
        if den > 0:
            cands.append((2 * S2 - 2 * u * S1 + u * (u + 1) * D) / den)
    cands.append(((n + r - 1) * S1 - 2 * S2) / (r * n))
    return min(cands)


def vals3(D, S1, S2, l, L):
    s = S1 - S2
    A = D - S1 + S2
    lo3 = max(0, 2 * S2 - S1)
    hi3 = min(S2, 3 * A)
    esc = 3 * l * D
    unam = L * hi3 + 3 * l * s
    maj = L * (3 * S2 - 2 * lo3)
    rand = L * S2 + 2 * l * s
    vdet = min(esc, unam, maj)
    return s, A, lo3, hi3, esc, unam, maj, rand, vdet, min(vdet, rand)


def risk3(x, y, z, D, S1, S2, l, L):
    s, A = S1 - S2, D - S1 + S2
    return (3 * x * L * S2 + 3 * l * (1 - x) * s + 3 * l * (1 - y) * A
            + 3 * L * z * (y - 3 * x))


def saddle_values(D, S1, S2, l, L):
    s, A, lo3, hi3 = vals3(D, S1, S2, l, L)[:4]
    zlo, zhi = Fraction(lo3, 3), Fraction(hi3, 3)
    corners = [(Fraction(0), Fraction(0)), (Fraction(0), Fraction(1)),
               (Fraction(1), Fraction(0)), (Fraction(1), Fraction(1))]
    # Maximin: B(z) = min over corners; concave piecewise linear in z.
    lines = []
    for (x, y) in corners:
        base = risk3(x, y, Fraction(0), D, S1, S2, l, L)
        slope = risk3(x, y, Fraction(1), D, S1, S2, l, L) - base
        lines.append((base, slope))
    zcands = {zlo, zhi}
    for i in range(4):
        for j in range(i + 1, 4):
            b1, s1 = lines[i]
            b2, s2 = lines[j]
            if s1 != s2:
                zc = (b2 - b1) / (s1 - s2)
                if zlo <= zc <= zhi:
                    zcands.add(zc)
    maximin = max(min(b + s * z for b, s in lines) for z in zcands)
    # Minimax: min over (x,y) of max(R(zlo), R(zhi)); kink where the two
    # endpoint values agree: -3x + y = 0 (when zlo < zhi).  Collect square
    # corners and kink/boundary intersections by solving 2x2 systems.
    judge_cands = list(corners)
    # edge lines in form p*x + q*y = c
    edge_lines = [(Fraction(1), Fraction(0), Fraction(0)),
                  (Fraction(1), Fraction(0), Fraction(1)),
                  (Fraction(0), Fraction(1), Fraction(0)),
                  (Fraction(0), Fraction(1), Fraction(1))]
    kink = (Fraction(-3), Fraction(1), Fraction(0))
    for (p, q, c) in edge_lines:
        det = kink[0] * q - kink[1] * p
        if det == 0:
            continue
        x = (kink[2] * q - kink[1] * c) / det
        y = (kink[0] * c - p * kink[2]) / det
        if 0 <= x <= 1 and 0 <= y <= 1:
            judge_cands.append((x, y))
    minimax = min(max(risk3(x, y, zlo, D, S1, S2, l, L),
                      risk3(x, y, zhi, D, S1, S2, l, L)) for (x, y) in judge_cands)
    return minimax, maximin, lines, zcands


def scaled_risk(Q, a, l, L, w):
    m = len(a) - 1
    n = 2 * m + 1
    tot = Fraction(0)
    for j in range(m + 1):
        pk = w[m + 1 + j]
        pnk = w[n - (m + 1 + j)]
        tot += L * a[j] * pk + l * (Q - a[j]) * (pk + pnk)
    return tot


def main():
    failures = []
    cases = 0

    def check(cond, label):
        nonlocal cases
        cases += 1
        if not cond:
            failures.append(label)

    # ---------- Boros-Prekopa bounds, attainment, LP sharpness ----------
    lp_keys = set()
    for n in (3, 5, 7):
        dists = []
        for w in product(range(3), repeat=n + 1):
            dists.append(w)
        for r in range(1, n + 1):
            for u in range(0, max(0, r - 1)):
                for wts in product(range(4), repeat=3):
                    w = [0] * (n + 1)
                    for pos, wt in zip((u, u + 1, r), wts):
                        w[pos] = wt
                    dists.append(tuple(w))
            for wts in product(range(4), repeat=3):
                w = [0] * (n + 1)
                for pos, wt in zip((0, r, n), wts):
                    w[pos] = wt
                dists.append(tuple(w))
        seen = set()
        b2int = [k * (k - 1) // 2 for k in range(n + 1)]
        for w in dists:
            if w in seen or not any(w):
                continue
            seen.add(w)
            D = sum(w)
            S1 = sum(k * x for k, x in enumerate(w))
            S2 = sum(b2int[k] * x for k, x in enumerate(w))
            for r in range(1, n + 1):
                T = tail(w, r)
                check(r * T <= S1, f"BP(b) n={n} r={r} w={w}")
                if r >= 2:
                    check(binom2(r) * T <= S2, f"BP(a) n={n} r={r}")
                for u in range(0, r - 1):
                    lhs = (r - u) * (r - u - 1) * T
                    rhs = 2 * S2 - 2 * u * S1 + u * (u + 1) * D
                    check(lhs <= rhs, f"BP low n={n} r={r} u={u} w={w}")
                    supp = {k for k, x in enumerate(w) if x != 0}
                    if supp <= {u, u + 1, r}:
                        check(lhs == rhs, f"BP low attainment n={n} r={r} u={u}")
                lhs = r * n * T
                rhs = (n + r - 1) * S1 - 2 * S2
                check(lhs <= rhs, f"BP high n={n} r={r} w={w}")
                supp = {k for k, x in enumerate(w) if x != 0}
                if supp <= {0, r, n}:
                    check(lhs == rhs, f"BP high attainment n={n} r={r}")
                lp_keys.add((n, r, D, S1, S2))
    sorted_keys = sorted(lp_keys)
    step = max(1, len(sorted_keys) // 600)
    for (n, r, D, S1, S2) in sorted_keys[::step]:
        lp = lp_max_tail(n, r, D, S1, S2)
        bd = bp_bound(n, r, D, S1, S2)
        check(lp is not None and lp == bd, f"BP LP sharpness n={n} r={r} D={D} S1={S1} S2={S2} lp={lp} bd={bd}")

    # ---------- n=3 saddle duality, iff, 9/7 ----------
    for D in range(1, 13):
        for S1 in range(0, 3 * D + 1):
            for S2 in range(0, S1 + 1):
                if not (S1 - S2 <= D and 2 * S1 - S2 <= 3 * D):
                    continue
                for (l, L) in ((0, 1), (1, 2), (1, 1), (2, 3)):
                    s, A, lo3, hi3, esc, unam, maj, rand, vdet, vmin = vals3(D, S1, S2, l, L)
                    minimax, maximin, lines, zcands = saddle_values(D, S1, S2, l, L)
                    check(minimax == vmin and maximin == vmin,
                          f"saddle D={D} S1={S1} S2={S2} l={l} L={L} mm={minimax} mx={maximin} v={vmin}")
                    # nature clamp point from the stated formula
                    M = min(L * S2 - l * s, 3 * l * A)
                    E = min(L * hi3, max(L * lo3, M))
                    zstar = Fraction(E, 3 * L)
                    bval = min(risk3(x, y, zstar, D, S1, S2, l, L)
                               for x in (0, 1) for y in (0, 1))
                    check(bval == vmin, f"zstar D={D} S1={S1} S2={S2} l={l} L={L}")
                    cond = (L * lo3 < L * S2 - l * s) and \
                           (L * S2 - l * s < min(L * hi3, 3 * l * A))
                    check(cond == (vmin < vdet), f"iff D={D} S1={S1} S2={S2} l={l} L={L}")
                    check(7 * vdet <= 9 * vmin, f"9/7 D={D} S1={S1} S2={S2} l={l} L={L}")
                    zlo, zhi = Fraction(lo3, 3), Fraction(hi3, 3)
                    det10 = max(risk3(1, 0, zlo, D, S1, S2, l, L),
                                risk3(1, 0, zhi, D, S1, S2, l, L))
                    check(det10 >= vdet, f"det(1,0) D={D} S1={S1} S2={S2} l={l} L={L}")
    ex = vals3(18, 21, 9, 1, 2)
    check(ex[8] == 54 and ex[9] == 42 and 7 * ex[8] == 9 * ex[9], "9/7 attainment (18,21,9,1,2)")

    # ---------- odd panels ----------
    for m in range(1, 6):
        n = 2 * m + 1
        D, S1, S2 = n * n, (m + 1) * n * (n - 1), m * m * (m + 1) * n
        l, L = n - 1, n
        Qq = n * (n - 1)
        aq = [(m + 1 + j) * (m + j) for j in range(m + 1)]
        check(all(0 <= x <= Qq for x in aq) and Qq > 0, f"quad valid m={m}")
        C = 8 * m * m + 5 * m + 1
        check(C < 2 * n * n and 2 * n * n - C == 3 * m + 1, f"gap m={m}")
        rhs5 = (m + 1) * L * (2 * S2) + l * (3 * m + 1) * ((n - 1) * S1 - 2 * S2)
        check(2 * n * n * rhs5 == (m + 1) * (C * Qq * (l * D)), f"ratio identity m={m}")
        # vertices of the feasible polytope
        verts = 0
        for tri in combinations(range(n + 1), 3):
            rows = [[1, 1, 1], list(tri), [binom2(k) for k in tri]]
            sol = solve3(rows, [D, S1, S2])
            if sol is None or any(v < 0 for v in sol):
                continue
            w = [Fraction(0)] * (n + 1)
            for v, k in zip(sol, tri):
                w[k] = v
            if moments(w) != (Fraction(D), Fraction(S1), Fraction(S2)):
                check(False, f"vertex moments m={m} tri={tri}")
                continue
            verts += 1
            rk = scaled_risk(Qq, aq, l, L, w)
            check((m + 1) * rk <= rhs5, f"quad Thm5 bound m={m} tri={tri}")
            check(2 * n * n * rk <= C * Qq * (l * D), f"quad Thm6 bound m={m} tri={tri}")
        check(verts > 0, f"vertices exist m={m}")
        # witnesses
        wA = [0] * (n + 1); wA[0] = 1; wA[m] = 2 * m * n; wA[n] = 2 * m
        wB = [0] * (n + 1); wB[0] = n; wB[m + 1] = n * (n - 1)
        check(moments(wA) == (D, S1, S2), f"wA moments m={m}")
        check(moments(wB) == (D, S1, S2), f"wB moments m={m}")
        for bits in product([0, 1], repeat=m + 1):
            a = list(bits)
            rA = scaled_risk(1, a, l, L, wA)
            rB = scaled_risk(1, a, l, L, wB)
            check(max(rA, rB) >= l * D, f"det separation m={m} bits={bits}")
            if a[0] == 0:
                check(rA >= l * D, f"det strategy A m={m} bits={bits}")
            else:
                check(rB >= l * D, f"det strategy B m={m} bits={bits}")

    # ---------- negative mutation controls ----------
    mutations = 0
    # mutated BP high coefficient (n+r instead of n+r-1) must break the
    # attainment equality on a distribution supported on {0, r, n}
    detected = False
    for n in (3, 5, 7):
        for r in range(1, n + 1):
            for wts in product(range(4), repeat=3):
                w = [0] * (n + 1)
                for pos, wt in zip((0, r, n), wts):
                    w[pos] = wt
                if not any(w):
                    continue
                D, S1, S2 = moments(w)
                if r * n * tail(w, r) == (n + r - 1) * S1 - 2 * S2 and \
                        r * n * tail(w, r) != (n + r) * S1 - 2 * S2:
                    detected = True
    mutations += 1
    check(detected, "mutation BP high coefficient not detected")
    # mutated Vmin (+1) must differ from recomputed minimax at attainment point
    mm, _, _, _ = saddle_values(18, 21, 9, 1, 2)
    mutations += 1
    check(mm + 1 != vals3(18, 21, 9, 1, 2)[9], "mutation Vmin not detected")
    # mutated witness (swap two weights) must break moments
    m = 2; n = 5
    wbad = [0] * (n + 1); wbad[0] = 2 * m * n; wbad[m] = 1; wbad[n] = 2 * m
    mutations += 1
    check(moments(wbad) != (n * n, (m + 1) * n * (n - 1), m * m * (m + 1) * n),
          "mutation witness not detected")
    # mutated ratio coefficient must break the exact identity
    mutations += 1
    ok = True
    for mm_ in range(1, 6):
        nn = 2 * mm_ + 1
        DD, SS1, SS2 = nn * nn, (mm_ + 1) * nn * (nn - 1), mm_ * mm_ * (mm_ + 1) * nn
        ll, LL = nn - 1, nn
        rhs5 = (mm_ + 1) * LL * (2 * SS2) + ll * (3 * mm_ + 1) * ((nn - 1) * SS1 - 2 * SS2)
        if 2 * nn * nn * rhs5 == (mm_ + 1) * ((8 * mm_ * mm_ + 5 * mm_ + 2) * (nn * (nn - 1)) * (ll * DD)):
            ok = False
    check(ok, "mutation ratio coefficient not detected")

    print(f"verify_judges_py: cases={cases} mutations={mutations} failures={len(failures)}")
    for label in failures[:20]:
        print(f"  FAIL: {label}")
    if failures:
        print("drift == NONZERO")
        return 1
    print("AUDIT PASS drift=0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
