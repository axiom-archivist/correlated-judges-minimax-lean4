#!/usr/bin/env python3
"""Exact Python cross-check for the correlated-judges moment bounds.

Author: Yassir Essai <yassirarchivist@proton.me> | MIT License.

Independent implementation (no shared code with the C++ verifier) using
``fractions.Fraction`` throughout.  It cross-checks the same witnesses
and bounds:

* closed-form discrete moment bound versus regional primal attainment
  on all fan-triangle barycentric witnesses (denominators 12 and 30)
  and on a dense D = 20 rational (p, q) grid, for k = 2..12;
* the same closed form versus exact three-point LP vertex enumeration
  on a deterministic subset of cases;
* strict comparison against the continuous Cantelli bound;
* the odd-k non-monotonic peak at q = p/2 and its linear decrease to
  the perfect-clone line, the k = 3 independence witness, the k = 3
  escalation thresholds, negative mutation controls, and the 16-cell
  complement-pair construction.

Exit code 0 iff every check passes (drift == 0).
"""

from fractions import Fraction
from itertools import combinations
import sys


def closed_form(k, t, D, M1, M2):
    candidates = [Fraction(D)]
    for m in range(0, t - 1):
        a = (t - m) * (t - m - 1)
        if a > 0:
            candidates.append(Fraction(M2 + m * (m + 1) * D - 2 * m * M1, a))
    if t >= 1:
        candidates.append(Fraction((t + k - 1) * M1 - M2, t * k))
    return min(candidates)


def high_bound(k, t, D, M1, M2):
    return Fraction((t + k - 1) * M1 - M2, t * k)


def lp_optimum(k, t, D, M1, M2):
    """Exact LP optimum by three-point vertex enumeration (Fractions)."""
    S0, S1, S2 = D, M1, M2 + M1
    best = None
    for a, b, c in combinations(range(k + 1), 3):
        wa = Fraction(S2 - (b + c) * S1 + b * c * S0, (a - b) * (a - c))
        wb = Fraction(S2 - (a + c) * S1 + a * c * S0, (b - a) * (b - c))
        wc = Fraction(S2 - (a + b) * S1 + a * b * S0, (c - a) * (c - b))
        if wa < 0 or wb < 0 or wc < 0:
            continue
        tail = Fraction(0)
        for pt, w in ((a, wa), (b, wb), (c, wc)):
            if pt >= t:
                tail += w
        if best is None or tail > best:
            best = tail
    return best


def fan_triangles(k, t):
    tris = {}
    for m in range(0, t - 1):
        tris[(m, m + 1, t)] = ("low", m)
    if t < k:
        tris[(0, t, k)] = ("high", None)
    for j in range(t + 1, k):
        tris[(t, j, j + 1)] = ("right", j)
    return tris


def moments_of(triple, weights):
    D = sum(weights)
    M1 = sum(w * x for w, x in zip(weights, triple))
    M2 = sum(w * x * (x - 1) for w, x in zip(weights, triple))
    return D, M1, M2


def dense_region_bound(k, t, D, M1, M2):
    """Regional bound by exact integer slack checks; None if infeasible."""
    for m in range(0, t - 1):
        s = t - m
        slack1 = M2 + m * (m + 1) * D - 2 * m * M1
        slack2 = (t + m - 1) * M1 - M2 - t * m * D
        slack3 = M2 + t * (m + 1) * D - (t + m) * M1
        if slack1 >= 0 and slack2 >= 0 and slack3 >= 0:
            alpha = (s - 1) * slack3
            beta = s * slack2
            gamma = slack1
            a = s * (s - 1)
            assert alpha + beta + gamma == a * D
            assert m * alpha + (m + 1) * beta + t * gamma == a * M1
            assert (m * (m - 1) * alpha + (m + 1) * m * beta
                    + t * (t - 1) * gamma) == a * M2
            return Fraction(slack1, a)
    if t < k:
        slack_a = M2 - (t - 1) * M1
        slack_b = (k - 1) * M1 - M2
        slack_c = M2 + t * k * D - (t + k - 1) * M1
        if slack_a >= 0 and slack_b >= 0 and slack_c >= 0:
            alpha = (k - t) * slack_c
            beta = k * slack_b
            gamma = t * slack_a
            b = t * k * (k - t)
            assert alpha + beta + gamma == b * D
            assert t * beta + k * gamma == b * M1
            assert t * (t - 1) * beta + k * (k - 1) * gamma == b * M2
            return Fraction(beta + gamma, b)
    S0, S1, S2 = D, M1, M2 + M1
    for j in range(t + 1, k):
        xs = (t, j, j + 1)
        ws = []
        ok = True
        for i, x in enumerate(xs):
            others = [y for y in xs if y != x]
            den = (x - others[0]) * (x - others[1])
            num = S2 - (others[0] + others[1]) * S1 + others[0] * others[1] * S0
            w = Fraction(num, den)
            if w < 0:
                ok = False
                break
            ws.append(w)
        if ok and moments_of(xs, ws) == (Fraction(D), Fraction(M1), Fraction(M2)):
            return Fraction(D)
    return None


def main():
    failures = []

    def check(cond, label):
        if not cond:
            failures.append(label)

    # ---- generate barycentric witnesses (with generating triangle) ----
    witnesses = {}  # (k,t,D,M1,M2) -> (kind, param, triple, weights)
    for k in range(2, 13):
        for t in range(1, k + 1):
            for triple, (kind, param) in fan_triangles(k, t).items():
                for S, step in ((12, 1), (30, 5)):
                    for wa in range(0, S + 1, step):
                        for wb in range(0, S + 1, step):
                            wc = S - wa - wb
                            if wc < 0 or wc % step:
                                continue
                            weights = (wa, wb, wc)
                            D, M1, M2 = moments_of(triple, weights)
                            key = (k, t, D, M1, M2)
                            if key not in witnesses:
                                witnesses[key] = (kind, param, triple, weights)

    # ---- dense D = 20 hull grid ----
    dense_keys = set()
    for k in range(2, 13):
        for t in range(1, k + 1):
            D = 20
            for M1 in range(0, k * D + 1, 2):
                lower = 0
                for j in range(k):
                    v = 2 * j * M1 - j * (j + 1) * D
                    if v > lower:
                        lower = v
                upper = (k - 1) * M1
                if upper < lower:
                    continue
                step = (upper - lower) // 12 + 1
                M2 = lower
                while M2 <= upper:
                    dense_keys.add((k, t, D, M1, M2))
                    M2 += step
                dense_keys.add((k, t, D, M1, upper))

    all_keys = sorted(set(witnesses) | dense_keys)
    mismatches = 0
    cant_applicable = cant_strict = cant_exceeds = 0
    lp_subset_checked = 0

    for idx, (k, t, D, M1, M2) in enumerate(all_keys):
        cf = closed_form(k, t, D, M1, M2)
        if (k, t, D, M1, M2) in witnesses:
            kind, param, triple, weights = witnesses[(k, t, D, M1, M2)]
            tail_w = sum(w for w, x in zip(weights, triple) if x >= t)
            if Fraction(tail_w) != cf:
                mismatches += 1
        else:
            bound = dense_region_bound(k, t, D, M1, M2)
            if bound is None or bound != cf:
                mismatches += 1
        # Cantelli comparison in probability units.
        mu = Fraction(M1, D)
        var = Fraction(M2 + M1, D) - mu * mu
        if var > 0 and Fraction(t) > mu:
            cant_applicable += 1
            cant = var / (var + (Fraction(t) - mu) ** 2)
            prob = cf / D
            if prob < cant:
                cant_strict += 1
            elif prob > cant:
                cant_exceeds += 1
        # Exact LP vertex enumeration on a deterministic subset.
        if idx % 197 == 0:
            lp = lp_optimum(k, t, D, M1, M2)
            lp_subset_checked += 1
            if lp is None or lp != cf:
                mismatches += 1

    check(mismatches == 0, "closed-form drift")
    check(cant_exceeds == 0 and cant_strict > 0, "Cantelli comparison")

    # ---- odd-k peak at q = p/2 ----
    for r in range(1, 6):
        k, t = 2 * r + 1, r + 1
        for a, b in ((1, 5), (2, 9), (3, 14), (1, 3)):
            if not (0 < 2 * a < b):
                continue
            D, M1, M2 = b, k * a, k * r * a
            cf = closed_form(k, t, D, M1, M2)
            check(cf == Fraction(k * a, t), f"odd peak r={r} a={a} b={b}")
            check(cf > a, f"odd peak exceeds single r={r}")
            D2, M12, M22 = b, k * a, k * (k - 1) * a
            check(closed_form(k, t, D2, M12, M22) == Fraction(a),
                  f"clone line r={r}")
            peak_prob = Fraction(k * a, t * b)
            clone_prob = Fraction(a, b)
            for s in range(5):
                D3, M13 = 4 * b, 4 * k * a
                M23 = 4 * k * r * a + s * k * r * a
                prob = high_bound(k, t, D3, M13, M23) / D3
                expect = peak_prob - Fraction(s, 4) * (peak_prob - clone_prob)
                check(prob == expect, f"linear ceiling r={r} s={s}")

    # ---- k = 3 witnesses and escalation ----
    w = (7, 6, 12, 0)
    D, M1, M2 = moments_of((0, 1, 2, 3), w)
    check((D, M1, M2) == (25, 30, 24), "k=3 independence moments")
    check(Fraction(12, 25) > Fraction(2, 5), "k=3 Condorcet failure")
    check(Fraction(12, 25) < Fraction(9, 17), "k=3 beats Cantelli 9/17")
    check(Fraction(M2, 150) == Fraction(4, 25), "k=3 rho=0")
    check(closed_form(3, 2, 5, 3, 3) == Fraction(3, 2), "k=3 peak closed form")
    esc_half = Fraction(1, 10) + Fraction(1, 2) * Fraction(3, 10)
    check(esc_half == Fraction(1, 4) and esc_half < Fraction(3, 10),
          "k=3 escalation beats majority at lam=1/2")
    esc_quarter = Fraction(1, 10) + Fraction(1, 4) * Fraction(3, 10)
    check(esc_quarter == Fraction(7, 40) and esc_quarter < Fraction(1, 5),
          "k=3 escalation beats single at lam=1/4")
    for w0 in range(5):
        for w1 in range(5):
            for w2 in range(5):
                for w3 in range(5):
                    ww = (w0, w1, w2, w3)
                    Dt, M1t, M2t = moments_of((0, 1, 2, 3), ww)
                    check(2 * (w1 + w2) + M2t == 2 * M1t, "k=3 disagreement identity")
                    check(6 * w3 <= M2t, "k=3 unanimous bound")
                    check(2 * w3 + 2 * M1t <= 2 * Dt + M2t, "k=3 second bound")

    # ---- negative mutation controls ----
    check(closed_form(3, 2, 5, 3, 3) + Fraction(1, 1000) != Fraction(3, 2),
          "mutation: perturbed bound detected")
    detected = False
    for (k, t, D, M1, M2) in all_keys[::131]:
        if t < 3:
            continue
        m = 1
        mutated = Fraction(M2 + m * (m - 1) * D - 2 * m * M1, (t - m) * (t - m - 1))
        if mutated != closed_form(k, t, D, M1, M2):
            detected = True
            break
    check(detected, "mutation: wrong low-coefficient detected")
    good = moments_of((0, 2), (7, 3))
    bad = moments_of((0, 2), (3, 7))
    check(good == (10, 6, 6) and bad != good, "mutation: corrupted witness detected")

    # ---- 16-cell complement-pair construction ----
    def cell_masses(cell):
        total = contra1 = contra2 = j1f = j2f = joint = 0
        for c in range(16):
            wgt = cell[c]
            b0 = (c % 2) == 1
            b1 = ((c // 2) % 2) == 1
            b2 = ((c // 4) % 2) == 1
            b3 = ((c // 8) % 2) == 1
            total += wgt
            if b0 and b1:
                contra1 += wgt
            if b2 and b3:
                contra2 += wgt
            if b1:
                j1f += wgt
            if b3:
                j2f += wgt
            if b1 and b3:
                joint += wgt
        return total, contra1, contra2, j1f, j2f, joint

    for D in range(9):
        for pF in range(D + 1):
            for qF in range(pF + 1):
                if not (2 * pF <= D + qF):
                    continue
                for pT in range(D - pF + 1):
                    cell = [0] * 16
                    cell[10] = qF
                    cell[2] = pF - qF
                    cell[8] = pF - qF
                    cell[0] = D - (2 * pF - qF)
                    got = cell_masses(cell)
                    check(got == (D, 0, 0, pF, pF, qF),
                          f"16-cell construction D={D} pT={pT} pF={pF} qF={qF}")
    # Unconditional subset inequalities on all single-cell masses.
    for c in range(16):
        for wgt in (1, 2, 5):
            cell = [0] * 16
            cell[c] = wgt
            _, contra1, contra2, j1f, j2f, _ = cell_masses(cell)
            check(contra1 <= j1f and contra2 <= j2f, "16-cell unconditional bound")

    print(f"verify_judges_py: cases={len(all_keys)} mismatches={mismatches} "
          f"lp_subset={lp_subset_checked}")
    print(f"cantelli: applicable={cant_applicable} strict={cant_strict} "
          f"exceeds={cant_exceeds}")
    print(f"failures: {len(failures)}")
    for label in failures[:20]:
        print(f"  FAIL: {label}")
    drift_zero = mismatches == 0 and not failures
    print("drift == " + ("0" if drift_zero else "NONZERO"))
    return 0 if drift_zero else 1


if __name__ == "__main__":
    sys.exit(main())
