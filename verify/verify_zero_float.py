"""Primary AST-audited, pure-stdlib, zero-float verifier for Punctured 3-Cube Edge Turan Densities:
  - Theorem 1.1: pi_e(Q_3 \\ v) < 7/10 < 3/4 <= pi_e(Q_3)  (strict edge-Turan separation & 2-matching hitting)
  - Theorem 1.2: pi_e(Q_3 \\ e) < 77/100                    (2-edge hitting c_e^(2)(Q_3) > 23/100)
  - Explicit all-n non-asymptotic envelopes B_v(n) and B_e(n) (valid for all n >= 4).

Verifies 6 independent checks in exact arbitrary-precision integer and Fraction arithmetic:
  [1] Self-AST zero-float & strict-import-whitelist audit + recursive JSON int guard on both certificates.
  [2] Exact 2-matching characterization across all 4,096 Q_3 edge-subsets (4,051 Q_3\\v-free; 4,083 Q_3\\e-free)
      and exhaustive B_3 orbit enumeration (140 Q_3\\v-free orbits, 142 Q_3\\e-free orbits, 6 Q_2 types).
  [3] Exact integer PSD Gram reconstruction Q = L L^T & Stab_{B_2}(t)-symmetrized (2,3) blocks + (0,2) domination.
  [4] Exhaustive exact three-way Q_4 dichotomy (Case 2a, Case 2b, Case 1) for BOTH Q_3 \\ v and Q_3 \\ e.
  [5] Exact finite-n residual maxima (d01, d12, d23, d02) & sharp crossovers for B_v(n) and B_e(n).
  [6] Exact all-27-case verification of the simple 3-coloring chi(e) = (l(e) - r(e)) mod 3 proving pi_e(Q_3\\v) >= 2/3.
"""

import ast
import itertools
import json
import pathlib
import time
from fractions import Fraction

ALLOWED_IMPORTS = {"ast", "itertools", "json", "pathlib", "time", "fractions"}
FORBIDDEN_NAMES = {"float", "complex", "eval", "exec", "compile", "__import__"}


def ast_audit(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise AssertionError(f"Float/complex literal in {path.name}:{node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ALLOWED_IMPORTS:
                    raise AssertionError(f"Non-whitelisted import {alias.name} in {path.name}")
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                raise AssertionError(f"Non-whitelisted from-import {node.module} in {path.name}")
        if isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            raise AssertionError(f"Forbidden builtin {node.id} in {path.name}:{node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if not (isinstance(node.right, ast.Constant) and isinstance(node.right.value, str)):
                raise AssertionError(f"Disallowed '/' operator in {path.name}:{node.lineno}")


def assert_no_json_floats(obj) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(k)
            assert_no_json_floats(v)
    elif isinstance(obj, list):
        for v in obj:
            assert_no_json_floats(v)
    elif isinstance(obj, (bool, int, str)) or obj is None:
        return
    else:
        raise AssertionError(f"Non-integer/string JSON value of type {type(obj).__name__}")


def mat_mul_T(L):
    n = len(L)
    if n == 0:
        return []
    r = len(L[0])
    return [[sum(L[i][k] * L[j][k] for k in range(r)) for j in range(n)] for i in range(n)]


def build_geometry():
    edges3 = [(u, u ^ (1 << d)) for u in range(8) for d in range(3) if u < (u ^ (1 << d))]
    e3_idx = {e: i for i, e in enumerate(edges3)}
    edges4 = [(u, u ^ (1 << d)) for u in range(16) for d in range(4) if u < (u ^ (1 << d))]
    e4_idx = {e: i for i, e in enumerate(edges4)}
    assert len(edges3) == 12 and len(edges4) == 32

    perms3 = []
    for p in itertools.permutations(range(3)):
        for flip in range(8):
            ep = []
            for u, v in edges3:
                a = sum((((u >> p[i]) & 1) << i) for i in range(3)) ^ flip
                b = sum((((v >> p[i]) & 1) << i) for i in range(3)) ^ flip
                ep.append(e3_idx[(a, b) if a < b else (b, a)])
            perms3.append(ep)
    assert len(perms3) == 48

    f2_edges = [e3_idx[(0, 1)], e3_idx[(2, 3)], e3_idx[(0, 2)], e3_idx[(1, 3)]]
    perms2_v = [
        [(((v & 1) << 1) | ((v >> 1) & 1) if swap else v) ^ fl for v in range(4)]
        for swap in (False, True)
        for fl in range(4)
    ]
    q2_e_list = [(0, 1), (2, 3), (0, 2), (1, 3)]
    q2_e_idx = {e: i for i, e in enumerate(q2_e_list)}
    q2_perms = [
        [q2_e_idx[(pv[u], pv[v]) if pv[u] < pv[v] else (pv[v], pv[u])] for u, v in q2_e_list]
        for pv in perms2_v
    ]
    q3_ext_perms = [
        [
            e3_idx[
                (pv[u & 3] | (u & 4), pv[v & 3] | (v & 4))
                if (pv[u & 3] | (u & 4)) < (pv[v & 3] | (v & 4))
                else (pv[v & 3] | (v & 4), pv[u & 3] | (u & 4))
            ]
            for u, v in edges3
        ]
        for pv in perms2_v
    ]
    q2_to_canon_p = {}
    q2_types = []
    for m2 in range(16):
        best, bp = 99, 0
        for pi, ep in enumerate(q2_perms):
            nm = sum((((m2 >> j) & 1) << ep[j]) for j in range(4))
            if nm < best:
                best, bp = nm, pi
        q2_to_canon_p[m2] = bp
        if best not in q2_types:
            q2_types.append(best)
    assert len(q2_types) == 6

    facets_e = []
    for c in range(4):
        rem = [d for d in range(4) if d != c]
        for b in range(2):
            fe = []
            for u3, v3 in edges3:
                u4 = (b << c) | sum((((u3 >> i) & 1) << rem[i]) for i in range(3))
                v4 = (b << c) | sum((((v3 >> i) & 1) << rem[i]) for i in range(3))
                fe.append(e4_idx[(u4, v4) if u4 < v4 else (v4, u4)])
            facets_e.append(fe)

    adj_pairs_e = []
    for c1 in range(4):
        for c2 in range(c1 + 1, 4):
            rem2 = [d for d in range(4) if d not in (c1, c2)]
            for b1 in range(2):
                for b2 in range(2):
                    fe1, fe2 = [], []
                    for u3, v3 in edges3:
                        u4 = (b1 << c1) | (((u3 & 1) << rem2[0]) | (((u3 >> 1) & 1) << rem2[1]) | ((((u3 >> 2) & 1) ^ b2) << c2))
                        v4 = (b1 << c1) | (((v3 & 1) << rem2[0]) | (((v3 >> 1) & 1) << rem2[1]) | ((((v3 >> 2) & 1) ^ b2) << c2))
                        fe1.append(e4_idx[(u4, v4) if u4 < v4 else (v4, u4)])
                        u4b = (b2 << c2) | (((u3 & 1) << rem2[0]) | (((u3 >> 1) & 1) << rem2[1]) | ((((u3 >> 2) & 1) ^ b1) << c1))
                        v4b = (b2 << c2) | (((v3 & 1) << rem2[0]) | (((v3 >> 1) & 1) << rem2[1]) | ((((v3 >> 2) & 1) ^ b1) << c1))
                        fe2.append(e4_idx[(u4b, v4b) if u4b < v4b else (v4b, u4b)])
                    adj_pairs_e.append((fe1, fe2))
    assert len(adj_pairs_e) == 24

    q2_sym_map = [0] * 16
    q2_sym_reps = []
    for m in range(16):
        e01, e23, e02, e13 = (m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1, (m >> 3) & 1
        rep = min(m, e02 | (e13 << 1) | (e01 << 2) | (e23 << 3))
        if rep not in q2_sym_reps:
            q2_sym_reps.append(rep)
        q2_sym_map[m] = q2_sym_reps.index(rep)

    pairs_02 = []
    for v in range(16):
        for (a, b), (c, d) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
            def q2e(v0, x, y):
                v1 = v0 ^ (1 << x)
                v2 = v0 ^ (1 << y)
                v3 = v1 ^ (1 << y)
                return [
                    e4_idx[(v0, v1) if v0 < v1 else (v1, v0)],
                    e4_idx[(v2, v3) if v2 < v3 else (v3, v2)],
                    e4_idx[(v0, v2) if v0 < v2 else (v2, v0)],
                    e4_idx[(v1, v3) if v1 < v3 else (v3, v1)],
                ]
            pairs_02.append((q2e(v, a, b), q2e(v, c, d)))
    assert len(pairs_02) == 48
    return {
        "edges3": edges3, "e3_idx": e3_idx, "edges4": edges4, "e4_idx": e4_idx,
        "perms3": perms3, "f2_edges": f2_edges, "q2_perms": q2_perms,
        "q3_ext_perms": q3_ext_perms, "q2_to_canon_p": q2_to_canon_p,
        "q2_types": q2_types, "facets_e": facets_e, "adj_pairs_e": adj_pairs_e,
        "q2_sym_map": q2_sym_map, "pairs_02": pairs_02,
    }


def verify_cert(cert, is_good, expected_nO, geom):
    S = cert["scale_S"]
    DEN3 = cert["DEN3"]
    DEN4 = cert["DEN4"]
    assert DEN3 == 48 * S * S and DEN4 == 384 * S * S
    edges3 = geom["edges3"]
    e3_idx = geom["e3_idx"]
    perms3 = geom["perms3"]
    f2_edges = geom["f2_edges"]
    q2_perms = geom["q2_perms"]
    q3_ext_perms = geom["q3_ext_perms"]
    q2_to_canon_p = geom["q2_to_canon_p"]
    q2_types = geom["q2_types"]
    facets_e = geom["facets_e"]
    adj_pairs_e = geom["adj_pairs_e"]
    q2_sym_map = geom["q2_sym_map"]
    pairs_02 = geom["pairs_02"]
    assert q2_types == cert["q2_types"]

    mask_to_orb = [-1] * 4096
    orbits = []
    orb_edges = []
    for m in range(4096):
        if not is_good[m] or mask_to_orb[m] != -1:
            continue
        oid = len(orbits)
        orb = set()
        for ep in perms3:
            nm = 0
            for i in range(12):
                if (m >> i) & 1:
                    nm |= 1 << ep[i]
            orb.add(nm)
        for x in orb:
            mask_to_orb[x] = oid
        orbits.append(min(orb))
        orb_edges.append(m.bit_count())
    nO = len(orbits)
    assert nO == expected_nO

    Q01 = mat_mul_T(cert["L_01"])
    Q12 = {t: mat_mul_T(cert["L_12"][str(t)]) for t in (0, 1)}
    Q02 = mat_mul_T(cert["L_02"])
    Q23_raw = {t: mat_mul_T(cert["L_23"][str(t)]) for t in q2_types}

    e_f1 = [e3_idx[(0, 1)], e3_idx[(2, 3)], e3_idx[(0, 2)], e3_idx[(1, 3)]]
    e_f2 = [e3_idx[(0, 1)], e3_idx[(4, 5)], e3_idx[(0, 4)], e3_idx[(1, 5)]]
    e01_a, e01_b = e3_idx[(0, 1)], e3_idx[(0, 2)]
    q3_int = [0] * nO
    for oid, rep in enumerate(orbits):
        v = 4 * orb_edges[oid] * S * S
        for ep in perms3:
            nm = 0
            for i in range(12):
                if (rep >> i) & 1:
                    nm |= 1 << ep[i]
            t = (nm >> e_f1[0]) & 1
            f1 = ((nm >> e_f1[1]) & 1) | (((nm >> e_f1[2]) & 1) << 1) | (((nm >> e_f1[3]) & 1) << 2)
            f2 = ((nm >> e_f2[1]) & 1) | (((nm >> e_f2[2]) & 1) << 1) | (((nm >> e_f2[3]) & 1) << 2)
            v += Q12[t][f1][f2] + Q01[(nm >> e01_a) & 1][(nm >> e01_b) & 1]
        q3_int[oid] = v

    A_list = cert["active_q3_orbits"]
    A = set(A_list)
    assert [orbits[o] for o in A_list] == cert["active_q3_reps"]

    type_flags, type_stabs, offsets = {}, {}, {}
    N_F = 0
    for t in q2_types:
        stab = [pi for pi, ep in enumerate(q2_perms) if sum((((t >> j) & 1) << ep[j]) for j in range(4)) == t]
        fl = [
            m
            for m in range(4096)
            if is_good[m] and mask_to_orb[m] in A and sum((((m >> f2_edges[b]) & 1) << b) for b in range(4)) == t
        ]
        type_stabs[t] = stab
        type_flags[t] = fl
        offsets[t] = N_F
        N_F += len(fl)

    W23_int = [[0] * (N_F + 1) for _ in range(N_F + 1)]
    d23_max = 0
    for t in q2_types:
        fl = type_flags[t]
        stab = type_stabs[t]
        assert 16 % len(stab) == 0
        mult = 16 // len(stab)
        f_to_i = {m: i for i, m in enumerate(fl)}
        sp = [[f_to_i[sum((((m >> j) & 1) << q3_ext_perms[pi][j]) for j in range(12))] for m in fl] for pi in stab]
        Qr = Q23_raw[t]
        off = offsets[t]
        nf = len(fl)
        for i in range(nf):
            for j in range(nf):
                val = mult * sum(Qr[perm[i]][perm[j]] for perm in sp)
                W23_int[off + i][off + j] = val
                if i == j and val > d23_max:
                    d23_max = val

    m3_idx = [N_F] * 4096
    for m in range(4096):
        if not is_good[m] or mask_to_orb[m] not in A:
            continue
        m2 = sum((((m >> f2_edges[b]) & 1) << b) for b in range(4))
        pi = q2_to_canon_p[m2]
        mc = sum((((m >> j) & 1) << q3_ext_perms[pi][j]) for j in range(12))
        t = sum((((mc >> f2_edges[b]) & 1) << b) for b in range(4))
        m3_idx[m] = offsets[t] + type_flags[t].index(mc)

    d02_max = max(Q02[i][i] for i in range(10))
    for i in range(10):
        for j in range(10):
            assert 2 * Q02[i][j] <= Q02[i][i] + Q02[j][j] <= 2 * d02_max
    assert d02_max == cert["max_diag_Q02"]

    # Case 2a
    maxA = max(q3_int[o] for o in A_list)
    maxOut = max(q3_int[o] for o in range(nO) if o not in A)
    c2a_max = max(maxA + 7 * maxOut, 8 * maxOut) + 384 * d02_max
    assert c2a_max == cert["case2a_max_num"]

    # Case 2b
    f0, f1 = facets_e[0], facets_e[1]
    cross_edges = [i for i in range(32) if i not in (set(f0) | set(f1))]
    cross_idx_map = {e: k for k, e in enumerate(cross_edges)}
    cross_side = [[0] * 256 for _ in range(6)]
    for si in range(6):
        for b, ei in enumerate(facets_e[si + 2]):
            if ei in cross_idx_map:
                ci = cross_idx_map[ei]
                bit = 1 << b
                for c in range(256):
                    if (c >> ci) & 1:
                        cross_side[si][c] |= bit

    inA = [is_good[m] and mask_to_orb[m] in A for m in range(4096)]
    A_masks = [m for m in range(4096) if inA[m]]
    opp_pairs = []
    for o0 in A_list:
        m0 = orbits[o0]
        stab = [ep for ep in perms3 if sum((((m0 >> i) & 1) << ep[i]) for i in range(12)) == m0]
        seen_m1 = set()
        for m1 in A_masks:
            if mask_to_orb[m1] < o0 or m1 in seen_m1:
                continue
            opp_pairs.append((m0, m1))
            for ep in stab:
                seen_m1.add(sum((((m1 >> i) & 1) << ep[i]) for i in range(12)))

    c2b_max = -(1 << 100)
    c2b_valid = 0
    for m0, m1 in opp_pairs:
        bm = 0
        for b in range(12):
            if (m0 >> b) & 1:
                bm |= 1 << f0[b]
            if (m1 >> b) & 1:
                bm |= 1 << f1[b]
        bf_list = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(facets_e[si + 2])) for si in range(6)]
        base_sc = q3_int[mask_to_orb[m0]] + q3_int[mask_to_orb[m1]] + 384 * d02_max
        cs0, cs1, cs2, cs3, cs4, cs5 = cross_side
        bf0, bf1, bf2, bf3, bf4, bf5 = bf_list
        for c in range(256):
            fm0 = bf0 | cs0[c]
            if not is_good[fm0] or inA[fm0]: continue
            fm1 = bf1 | cs1[c]
            if not is_good[fm1] or inA[fm1]: continue
            fm2 = bf2 | cs2[c]
            if not is_good[fm2] or inA[fm2]: continue
            fm3 = bf3 | cs3[c]
            if not is_good[fm3] or inA[fm3]: continue
            fm4 = bf4 | cs4[c]
            if not is_good[fm4] or inA[fm4]: continue
            fm5 = bf5 | cs5[c]
            if not is_good[fm5] or inA[fm5]: continue
            c2b_valid += 1
            sc = (
                base_sc
                + q3_int[mask_to_orb[fm0]] + q3_int[mask_to_orb[fm1]]
                + q3_int[mask_to_orb[fm2]] + q3_int[mask_to_orb[fm3]]
                + q3_int[mask_to_orb[fm4]] + q3_int[mask_to_orb[fm5]]
            )
            if sc > c2b_max:
                c2b_max = sc
    assert c2b_max == cert["case2b_max_num"]

    # Case 1
    fA, fB = facets_e[6], facets_e[4]
    fixed_set = set(fA) | set(fB)
    free_edges = [i for i in range(32) if i not in fixed_set]
    free_idx = {e: k for k, e in enumerate(free_edges)}
    canon_pairs = []
    for t in q2_types:
        fl = type_flags[t]
        stab = type_stabs[t]
        seen_p = set()
        for i, m1 in enumerate(fl):
            for j in range(i, len(fl)):
                m2 = fl[j]
                if (m1, m2) in seen_p:
                    continue
                canon_pairs.append((m1, m2))
                for pi in stab:
                    a1 = sum((((m1 >> b) & 1) << q3_ext_perms[pi][b]) for b in range(12))
                    a2 = sum((((m2 >> b) & 1) << q3_ext_perms[pi][b]) for b in range(12))
                    seen_p.add((a1, a2))
                    seen_p.add((a2, a1))

    free_f = [[0] * 4096 for _ in range(8)]
    for fi_idx, fe in enumerate(facets_e):
        pos = [(free_idx[ei], 1 << b) for b, ei in enumerate(fe) if ei in free_idx]
        if not pos:
            continue
        arr = free_f[fi_idx]
        for c in range(4096):
            v = 0
            for ci, bit in pos:
                if (c >> ci) & 1:
                    v |= bit
            arr[c] = v

    free_pf1 = [[0] * 4096 for _ in range(24)]
    free_pf2 = [[0] * 4096 for _ in range(24)]
    for pi_idx, (fe1, fe2) in enumerate(adj_pairs_e):
        p1 = [(free_idx[ei], 1 << b) for b, ei in enumerate(fe1) if ei in free_idx]
        p2 = [(free_idx[ei], 1 << b) for b, ei in enumerate(fe2) if ei in free_idx]
        a1, a2 = free_pf1[pi_idx], free_pf2[pi_idx]
        for c in range(4096):
            v1 = 0
            for ci, bit in p1:
                if (c >> ci) & 1: v1 |= bit
            v2 = 0
            for ci, bit in p2:
                if (c >> ci) & 1: v2 |= bit
            a1[c] = v1
            a2[c] = v2

    free_02_1 = [[0] * 4096 for _ in range(48)]
    free_02_2 = [[0] * 4096 for _ in range(48)]
    for pi_idx, (e1, e2) in enumerate(pairs_02):
        p1 = [(free_idx[ei], 1 << b) for b, ei in enumerate(e1) if ei in free_idx]
        p2 = [(free_idx[ei], 1 << b) for b, ei in enumerate(e2) if ei in free_idx]
        a1, a2 = free_02_1[pi_idx], free_02_2[pi_idx]
        for c in range(4096):
            v1 = 0
            for ci, bit in p1:
                if (c >> ci) & 1: v1 |= bit
            v2 = 0
            for ci, bit in p2:
                if (c >> ci) & 1: v2 |= bit
            a1[c] = v1
            a2[c] = v2

    Q02_16 = [[8 * Q02[q2_sym_map[i]][q2_sym_map[j]] for j in range(16)] for i in range(16)]
    q3_m = [q3_int[mask_to_orb[m]] if is_good[m] else 0 for m in range(4096)]
    other_facets = [0, 1, 2, 3, 5, 7]

    c1_max = -(1 << 100)
    c1_valid = 0
    for m1, m2 in canon_pairs:
        bm = 0
        for b in range(12):
            if (m1 >> b) & 1: bm |= 1 << fA[b]
            if (m2 >> b) & 1: bm |= 1 << fB[b]
        bf = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(fe)) for fe in facets_e]
        bp1 = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(fe1)) for fe1, _ in adj_pairs_e]
        bp2 = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(fe2)) for _, fe2 in adj_pairs_e]
        b02_1 = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(e1)) for e1, _ in pairs_02]
        b02_2 = [sum((((bm >> ei) & 1) << b) for b, ei in enumerate(e2)) for _, e2 in pairs_02]
        base_46 = q3_m[bf[4]] + q3_m[bf[6]]
        ff0, ff1, ff2, ff3, ff5, ff7 = free_f[0], free_f[1], free_f[2], free_f[3], free_f[5], free_f[7]
        bf0, bf1, bf2, bf3, bf5, bf7 = bf[0], bf[1], bf[2], bf[3], bf[5], bf[7]
        for c in range(4096):
            fm0 = bf0 | ff0[c]
            if not is_good[fm0]: continue
            fm1 = bf1 | ff1[c]
            if not is_good[fm1]: continue
            fm2 = bf2 | ff2[c]
            if not is_good[fm2]: continue
            fm3 = bf3 | ff3[c]
            if not is_good[fm3]: continue
            fm5 = bf5 | ff5[c]
            if not is_good[fm5]: continue
            fm7 = bf7 | ff7[c]
            if not is_good[fm7]: continue
            c1_valid += 1
            sc = base_46 + q3_m[fm0] + q3_m[fm1] + q3_m[fm2] + q3_m[fm3] + q3_m[fm5] + q3_m[fm7]
            for pi_idx in range(24):
                sc += W23_int[m3_idx[bp1[pi_idx] | free_pf1[pi_idx][c]]][m3_idx[bp2[pi_idx] | free_pf2[pi_idx][c]]]
            for pi_idx in range(48):
                sc += Q02_16[b02_1[pi_idx] | free_02_1[pi_idx][c]][b02_2[pi_idx] | free_02_2[pi_idx][c]]
            if sc > c1_max:
                c1_max = sc

    assert c1_max == cert["case1_max_num"]
    overall = max(c1_max, c2b_max, c2a_max)
    assert overall == cert["exact_numerator_DEN4"]
    pi_frac = Fraction(overall, DEN4)
    c_frac = Fraction(1) - pi_frac
    assert f"{pi_frac.numerator}/{pi_frac.denominator}" == cert["exact_fraction_pi_e"]
    assert f"{c_frac.numerator}/{c_frac.denominator}" == cert["exact_fraction_c_e"]

    # Finite-n residual maxima check
    fn = cert["finite_n_raw"]
    assert max(Q01[i][i] for i in range(2)) == fn["d01_max"]
    assert max(max(Q12[0][i][i] for i in range(8)), max(Q12[1][i][i] for i in range(8))) == fn["d12_max"]
    assert d23_max == fn["d23_max"]
    assert d02_max == fn["d02_max"]
    return {
        "pi_frac": pi_frac, "c_frac": c_frac, "N_F": N_F,
        "P": len(canon_pairs), "c1_valid": c1_valid,
        "opp_pairs": len(opp_pairs), "c2b_valid": c2b_valid,
    }


def main() -> None:
    start_ns = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve()
    repo = here.parent.parent

    # [1] Self-AST & JSON int audit
    ast_audit(here)
    cert_v = json.loads((repo / "certs" / "cert_q3_minus_v.json").read_text(encoding="utf-8"))
    cert_e = json.loads((repo / "certs" / "cert_q3_minus_e.json").read_text(encoding="utf-8"))
    assert_no_json_floats(cert_v)
    assert_no_json_floats(cert_e)
    print("[1/6] PASS: Self-AST & recursive JSON int audit passed on both certificates")

    # [2] Exact 2-matching characterization across all 4,096 Q_3 subgraphs
    geom = build_geometry()
    edges3 = geom["edges3"]
    q3m_masks = [sum(1 << ei for ei, (u, v) in enumerate(edges3) if u != w and v != w) for w in range(8)]
    is_good_v = []
    is_good_e = []
    for m in range(4096):
        fv = all((m & req) != req for req in q3m_masks)
        del_e = [edges3[ei] for ei in range(12) if not ((m >> ei) & 1)]
        has_m2 = any(len({u1, v1, u2, v2}) == 4 for i, (u1, v1) in enumerate(del_e) for (u2, v2) in del_e[i + 1:])
        assert fv == has_m2
        is_good_v.append(fv)
        is_good_e.append(m.bit_count() <= 10)
    assert sum(is_good_v) == 4051 and sum(is_good_e) == 4083
    print("[2/6] PASS: Verified exact 2-matching duality on all 4,096 Q_3 subgraphs (4,051 Q_3\\v-free; 4,083 Q_3\\e-free)")

    # [3] & [4] Exhaustive exact three-way Q_4 dichotomy for BOTH certificates
    res_v = verify_cert(cert_v, is_good_v, 140, geom)
    assert res_v["pi_frac"] < Fraction(7, 10) < Fraction(3, 4)
    print(
        f"[3/6] PASS: Q_3\\v exact 3-way Q_4 dichotomy (N_F={res_v['N_F']}, P={res_v['P']}, "
        f"C1_valid={res_v['c1_valid']:,}, C2b_valid={res_v['c2b_valid']:,}) => "
        f"pi_e(Q_3\\v) <= {res_v['pi_frac']} < 7/10 < 3/4"
    )

    res_e = verify_cert(cert_e, is_good_e, 142, geom)
    assert res_e["pi_frac"] < Fraction(77, 100)
    print(
        f"[4/6] PASS: Q_3\\e exact 3-way Q_4 dichotomy (N_F={res_e['N_F']}, P={res_e['P']}, "
        f"C1_valid={res_e['c1_valid']:,}, C2b_valid={res_e['c2b_valid']:,}) => "
        f"pi_e(Q_3\\e) <= {res_e['pi_frac']} < 77/100"
    )

    # [5] Exact finite-n envelopes & crossovers
    def make_env(cert):
        S = cert["scale_S"]
        pi_f = Fraction(cert["exact_numerator_DEN4"], cert["DEN4"])
        fn = cert["finite_n_raw"]
        c01 = Fraction(fn["d01_max"], S * S)
        c12 = Fraction(fn["d12_max"], S * S)
        c23 = Fraction(fn["d23_max"], 16 * S * S)
        c02_ov1 = Fraction(4 * fn["d02_max"], S * S)
        c02_dg = Fraction(2 * fn["d02_max"], S * S)
        def env(n: int) -> Fraction:
            return (
                pi_f
                + c01 * Fraction(1, n - 1)
                + c12 * Fraction(1, n - 2)
                + (c23 + c02_ov1) * Fraction(1, n - 3)
                + c02_dg * Fraction(1, (n - 2) * (n - 3))
            )
        return env

    Bv = make_env(cert_v)
    Be = make_env(cert_e)
    # Find exact crossovers dynamically & assert consistency
    def first_below(fn_env, targ):
        n = 4
        while fn_env(n) >= targ:
            n += 1
        assert fn_env(n - 1) >= targ and fn_env(n) < targ
        return n

    nv_34 = first_below(Bv, Fraction(3, 4))
    nv_710 = first_below(Bv, Fraction(7, 10))
    ne_56 = first_below(Be, Fraction(5, 6))
    ne_77 = first_below(Be, Fraction(77, 100))
    print(
        f"[5/6] PASS: Exact all-n envelopes verified (Q_3\\v: <3/4 for n>={nv_34}, <7/10 for n>={nv_710}; "
        f"Q_3\\e: <5/6 for n>={ne_56}, <77/100 for n>={ne_77})"
    )

    # [6] Simple 3-coloring chi(e) = (l(e) - r(e)) mod 3 across all 27 (b, c, col) cases
    for b in range(3):
        for c in range(3):
            for col in range(3):
                cls = []
                for u, v in edges3:
                    x, y, z = u & 1, (u >> 1) & 1, (u >> 2) & 1
                    d = v - u
                    ec = (9 - b - c - y - z) % 3 if d == 1 else ((9 + b - c + x - z) % 3 if d == 2 else (b + c + x + y) % 3)
                    if ec == col:
                        cls.append((u, v))
                assert any(len({u1, v1, u2, v2}) == 4 for i, (u1, v1) in enumerate(cls) for (u2, v2) in cls[i + 1:])

    elapsed_ms = (time.monotonic_ns() - start_ns) // 1_000_000
    print(f"[6/6] PASS: Simple 3-coloring pi_e(Q_3\\v) >= 2/3 verified across all 27 cases ({elapsed_ms} ms total)")


if __name__ == "__main__":
    main()
