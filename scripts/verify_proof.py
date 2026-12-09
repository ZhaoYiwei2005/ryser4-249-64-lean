#!/usr/bin/env python3
"""
Standalone Constructive & Adversarial Verification Suite for:
  Theorem (r = 4 Ryser Universal Explicit Linear Bound):
    For every finite 4-partite 4-uniform hypergraph H,
      64 * tau(H) <= 249 * nu(H)   (tau(H) <= 3.890625 * nu(H)).

Zero external dependencies (Python 3 standard library only).
Uses exact rational arithmetic (fractions.Fraction) — never floating point for certificates!

Verifies:
  1. Exact rational Farkas certificates for:
       - Lemma 2 (r = 3 elementary bound: 7 * tau <= 19 * nu)
       - Lemma 5 (8/3 residual theorem: 3 * tau(H_rem) <= 8 * p)
       - Main Theorem (unconditional r = 4: 64 * tau <= 249 * nu)
       - Aharoni-conditional Corollary (r = 4 given tau3 <= 2*nu3: 7 * tau <= 27 * nu)
  2. Lemma 3 (Two-Disjoint-Triples Lemma): constructive 2-cover on 5,000 maximal intersecting trials.
  3. Lemma 4 (One-Pair Local Lemma): exact case-split verification on 10,000 abstract CoreIntersect trials.
  4. Lemma 2 (r = 3, 19/7): constructive cover on 500 random & adversarial 3-partite 3-graphs.
  5. Main Theorem (r = 4, 249/64): constructive cover on 1x, 2x, 3x truncated PG(2,3) and
     500 perturbed/glued PG(2,3) and random 4-partite 4-graphs.
"""
import random
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact Branch-and-Bound Solvers & Extremal Constructions
# ---------------------------------------------------------------------------
def tau_exact(edges, upper=None):
    """Exact minimum transversal / vertex-cover size of a 4-partite 4-graph."""
    if not edges:
        return 0
    edges = list(set(edges))
    v2i = {}
    e_verts = []
    for e in edges:
        vs = []
        for p in range(4):
            k = (p, e[p])
            if k not in v2i:
                v2i[k] = len(v2i)
            vs.append(v2i[k])
        e_verts.append(tuple(vs))

    n_e = len(e_verts)
    n_v = len(v2i)
    v_mask = [0] * n_v
    for ei, vs in enumerate(e_verts):
        bit = 1 << ei
        for v in vs:
            v_mask[v] |= bit

    if upper is None:
        upper = min(len(set(e[p] for e in edges)) for p in range(4))
    best = [upper]

    def dfs(uncov, cur):
        if uncov == 0:
            if cur < best[0]:
                best[0] = cur
            return
        if cur >= best[0]:
            return
        lb = 0
        tmp = uncov
        while tmp:
            lsb = tmp & -tmp
            ei = lsb.bit_length() - 1
            lb += 1
            if cur + lb >= best[0]:
                return
            for v in e_verts[ei]:
                tmp &= ~v_mask[v]
        lsb = uncov & -uncov
        ei = lsb.bit_length() - 1
        vs = sorted(e_verts[ei], key=lambda v: (v_mask[v] & uncov).bit_count(), reverse=True)
        for v in vs:
            dfs(uncov & ~v_mask[v], cur + 1)

    dfs((1 << n_e) - 1, 0)
    return best[0]


def pg23_truncated():
    """Truncated PG(2,3): 9 edges on 4 parts of size 3, nu = 1, tau = 3."""
    return [(x, y, (x + y) % 3, (x + 2 * y) % 3) for x in range(3) for y in range(3)]


def is_cover(edges, cover):
    return all(any((p, e[p]) in cover for p in range(4)) for e in edges)


def inter4(e, f):
    return any(e[k] == f[k] for k in range(4))


# ---------------------------------------------------------------------------
# 1. Exact Rational Farkas Certificate Verification
# ---------------------------------------------------------------------------
def verify_exact_rational_certificates():
    print("=== 1. Exact Rational Farkas Certificates (fractions.Fraction) ===")
    # Lemma 2 (r = 3): 2/7 * (2k + a1 + 5*a2) + 5/7 * (3k - a1 - 2*a2) <= (19/7)*k
    w1, w2 = Fraction(2, 7), Fraction(5, 7)
    assert w1 > 0 and w2 > 0 and w1 + w2 == 1
    assert w1 * 2 + w2 * 3 == Fraction(19, 7)
    assert w1 * 1 + w2 * (-1) <= 0
    assert w1 * 5 + w2 * (-2) <= 0
    print(f"  [OK] r=3 Lemma 2: {w1}*C1 + {w2}*C2 <= {Fraction(19, 7)}*nu")

    # Lemma 5 (Residual 8/3): 1/2 * (2p + s3) + 1/2 * (10p/3 - s3) = (8/3)*p
    wA, wB = Fraction(1, 2), Fraction(1, 2)
    assert wA > 0 and wB > 0 and wA + wB == 1
    assert wA * 2 + wB * Fraction(10, 3) == Fraction(8, 3)
    assert wA * 1 + wB * (-1) == 0
    print(f"  [OK] Residual Lemma 5: {wA}*CoverA + {wB}*CoverB_avg <= {Fraction(8, 3)}*p")

    # Main Theorem (unconditional r = 4, c3 = 19/7):
    c3 = Fraction(19, 7)
    u1, u2 = Fraction(7, 64), Fraction(57, 64)
    assert u1 > 0 and u2 > 0 and u1 + u2 == 1
    assert u1 * 3 + u2 * 4 == Fraction(249, 64)
    assert u1 * c3 + u2 * Fraction(-1, 3) == 0
    assert u1 * (2 * c3) + u2 * (-1) <= 0
    assert u1 * 10 + u2 * (-3) <= 0
    print(f"  [OK] Unconditional r=4: {u1}*C1 + {u2}*C2 <= {Fraction(249, 64)}*nu (= {float(Fraction(249, 64)):.6f}*nu)")

    # Aharoni-conditional Corollary (r = 4, c3 = 2):
    v1, v2 = Fraction(1, 7), Fraction(6, 7)
    assert v1 > 0 and v2 > 0 and v1 + v2 == 1
    assert v1 * 3 + v2 * 4 == Fraction(27, 7)
    assert v1 * 2 + v2 * Fraction(-1, 3) == 0
    assert v1 * 4 + v2 * (-1) <= 0
    assert v1 * 10 + v2 * (-3) <= 0
    print(f"  [OK] Conditional-on-Aharoni r=4: {v1}*C1 + {v2}*C2 <= {Fraction(27, 7)}*nu (= {float(Fraction(27, 7)):.6f}*nu)")


# ---------------------------------------------------------------------------
# 2. Constructive König's Theorem
# ---------------------------------------------------------------------------
def konig_matching_and_cover(edges_2d):
    adj = {}
    L_nodes, R_nodes = set(), set()
    for u, v in edges_2d:
        L_nodes.add(u); R_nodes.add(v)
        adj.setdefault(u, set()).add(v)
    match_l, match_r = {}, {}

    def dfs(u, vis):
        for v in adj.get(u, ()):
            if v in vis:
                continue
            vis.add(v)
            if v not in match_r or dfs(match_r[v], vis):
                match_r[v] = u
                match_l[u] = v
                return True
        return False

    for u in L_nodes:
        dfs(u, set())
    vis_L, vis_R = set(), set()
    stack = [u for u in L_nodes if u not in match_l]
    while stack:
        u = stack.pop()
        if u in vis_L:
            continue
        vis_L.add(u)
        for v in adj.get(u, ()):
            if v not in vis_R and match_l.get(u) != v:
                vis_R.add(v)
                if v in match_r and match_r[v] not in vis_L:
                    stack.append(match_r[v])
    cover_L = L_nodes - vis_L
    cover_R = vis_R
    matching = list(match_l.items())
    assert len(cover_L) + len(cover_R) == len(matching)
    assert all((u in cover_L) or (v in cover_R) for u, v in edges_2d)
    return matching, cover_L, cover_R


# ---------------------------------------------------------------------------
# 3. Constructive Lemma 3 (Two-Disjoint-Triples Lemma)
# ---------------------------------------------------------------------------
def constructive_two_disjoint_triples_cover(edges, A, B):
    for c in range(3):
        cand = {(c, A[c]), (c, B[c])}
        if is_cover(edges, cand):
            return cand
    v4s = list({e[3] for e in edges})
    AB_verts = [(c, A[c]) for c in range(3)] + [(c, B[c]) for c in range(3)]
    cands = []
    for i in range(len(v4s)):
        cands.append({(3, v4s[i])})
        for j in range(i + 1, len(v4s)):
            cands.append({(3, v4s[i]), (3, v4s[j])})
    for z in v4s:
        for v in AB_verts:
            cands.append({(3, z), v})
    for i in range(len(AB_verts)):
        for j in range(i + 1, len(AB_verts)):
            cands.append({AB_verts[i], AB_verts[j]})
    for cand in cands:
        if is_cover(edges, cand):
            return cand
    raise AssertionError(f"Lemma 3 failed on {edges}")


def test_lemma3(trials=5000):
    print(f"\n=== 2. Testing Lemma 3 (Two-Disjoint-Triples, {trials} maximal intersecting trials) ===")
    rng = random.Random(101)
    A, B = (0, 0, 0), (1, 1, 1)
    for _ in range(trials):
        sz = rng.choice([3, 4, 5])
        cands = [(v0, v1, v2, v3)
                 for v0 in range(sz) for v1 in range(sz) for v2 in range(sz)
                 if (v0 == 0 or v1 == 0 or v2 == 0) and (v0 == 1 or v1 == 1 or v2 == 1)
                 for v3 in range(sz)]
        rng.shuffle(cands)
        H = []
        for e in cands[:80]:
            if all(inter4(e, f) for f in H):
                H.append(e)
        C = constructive_two_disjoint_triples_cover(H, A, B)
        assert len(C) <= 2 and is_cover(H, C)
    print(f"  [OK] Passed all {trials} maximal intersecting trials!")


# ---------------------------------------------------------------------------
# 4. Adversarial Verification of Lemma 4 (One-Pair Local Lemma, CoreIntersect)
# ---------------------------------------------------------------------------
def test_lemma4_core_intersect(trials=10000):
    print(f"\n=== 3. Testing Lemma 4 (One-Pair Local Lemma, {trials} abstract CoreIntersect trials) ===")
    rng = random.Random(42)
    U = [{0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}]
    tau3_hits = 0
    for _ in range(trials):
        cands_core, cands_non = [], []
        for v0 in range(5):
            for v1 in range(5):
                for v2 in range(5):
                    if not ((v0 == 0 or v1 == 0 or v2 == 0) and (v0 == 1 or v1 == 1 or v2 == 1)):
                        continue
                    is_dbl = (v0 in (0, 1) and v1 in (0, 1) and v2 in (0, 1))
                    in_U = (v0 in U[0] and v1 in U[1] and v2 in U[2])
                    for v3 in range(4):
                        e = (v0, v1, v2, v3)
                        (cands_core if (is_dbl or not in_U) else cands_non).append(e)
        rng.shuffle(cands_core)
        rng.shuffle(cands_non)
        # Vary core size (0..8) so thousands of non-intersecting tau(H)=3 instances are generated!
        k_core = rng.randint(0, 8)
        H_core = []
        for e in cands_core:
            if len(H_core) >= k_core:
                break
            if all(inter4(e, f) for f in H_core):
                H_core.append(e)
        H_non = [e for e in cands_non[:50] if all(inter4(e, f) for f in H_core)]
        H = list(set(H_core + H_non))
        tH = tau_exact(H, upper=4)
        assert tH <= 3
        sL = sum(tau_exact([e for e in H if e[c] not in U[c]], upper=3) for c in range(3))
        assert sL <= 4, f"Lemma 4(b) violated: sL={sL}"
        if tH >= 3:
            tau3_hits += 1
            assert sL <= 1, f"Lemma 4(a) violated: tH={tH}, sL={sL}"
    print(f"  [OK] Passed all {trials} trials ({tau3_hits} with tau(H)=3)!")


# ---------------------------------------------------------------------------
# 5. Constructive Lemma 2 (r = 3, 7 * tau <= 19 * nu)
# ---------------------------------------------------------------------------
def max_matching3(edges):
    if not edges:
        return []
    edges = list(set(edges))
    vmap = [{}, {}, {}]
    em = []
    for e in edges:
        ms = []
        for p in range(3):
            if e[p] not in vmap[p]:
                vmap[p][e[p]] = 1 << len(vmap[p])
            ms.append(vmap[p][e[p]])
        em.append(tuple(ms))
    best, cur, n = [[]], [], len(edges)

    def dfs(start, u0, u1, u2):
        if len(cur) > len(best[0]):
            best[0] = list(cur)
        if len(cur) + (n - start) <= len(best[0]):
            return
        for i in range(start, n):
            m0, m1, m2 = em[i]
            if (u0 & m0) or (u1 & m1) or (u2 & m2):
                continue
            cur.append(edges[i])
            dfs(i + 1, u0 | m0, u1 | m1, u2 | m2)
            cur.pop()

    dfs(0, 0, 0, 0)
    return best[0]


def constructive_r3_cover_19_7(edges):
    M = max_matching3(edges)
    k = len(M)
    V0_M, V1_M, V2_M = {e[0] for e in M}, {e[1] for e in M}, {e[2] for e in M}
    H3 = [e for e in edges if e[0] not in V0_M and e[1] not in V1_M and e[2] in V2_M]
    S, used_0, used_1 = [], set(), set()
    changed = True
    while changed:
        changed = False
        S_set = set(S)
        for m in M:
            if m in S_set:
                continue
            cand = [e for e in H3 if e[2] == m[2] and e[0] not in used_0 and e[1] not in used_1]
            found = None
            for i in range(len(cand)):
                for j in range(i + 1, len(cand)):
                    if cand[i][0] != cand[j][0] and cand[i][1] != cand[j][1]:
                        found = (cand[i], cand[j]); break
                if found:
                    break
            if found:
                S.append(m)
                used_0.add(found[0][0]); used_0.add(found[1][0])
                used_1.add(found[0][1]); used_1.add(found[1][1])
                changed = True
                break
    S_v2 = {m[2] for m in S}
    H3_rem = [e for e in H3 if e[2] not in S_v2 and e[0] not in used_0 and e[1] not in used_1]
    pair_to_edge = {(e[0], e[1]): e for e in H3_rem}
    match_2d, cov0, cov1 = konig_matching_and_cover(list(pair_to_edge.keys()))
    N_star = [pair_to_edge[uv] for uv in match_2d]
    assert len({e[2] for e in N_star}) == len(N_star)
    a2, a1 = len(S), len(N_star)

    C1 = ({(0, x) for x in V0_M} | {(1, x) for x in V1_M} | {(2, x) for x in S_v2} |
          {(0, x) for x in used_0} | {(1, x) for x in used_1} |
          {(0, x) for x in cov0} | {(1, x) for x in cov1})
    assert len(C1) <= 2 * k + a1 + 5 * a2
    assert all(any((p, e[p]) in C1 for p in range(3)) for e in edges)

    v2_to_m = {m[2]: m for m in M}
    M1_map = {v2_to_m[g[2]]: g for g in N_star}
    M1_set, S_set = set(M1_map.keys()), set(S)
    M0 = [m for m in M if m not in M1_set and m not in S_set]
    C2 = {(p, m[p]) for m in M0 for p in range(3)} | {(2, m[2]) for m in list(M1_set) + S}
    rem = [e for e in edges if not any((p, e[p]) in C2 for p in range(3))]
    for m, g in M1_map.items():
        Hm = [e for e in rem if (e[0] == m[0] and e[1] == g[1]) or (e[0] == g[0] and e[1] == m[1])]
        if not Hm:
            continue
        found_v = next((v for v in [(0, m[0]), (0, g[0]), (2, Hm[0][2])]
                        if all(e[v[0]] == v[1] for e in Hm)), None)
        assert found_v is not None
        C2.add(found_v)
    assert len(C2) <= 3 * k - a1 - 2 * a2
    assert all(any((p, e[p]) in C2 for p in range(3)) for e in edges)
    best_C = C1 if len(C1) <= len(C2) else C2
    assert 7 * len(best_C) <= 19 * k
    return best_C, k


# ---------------------------------------------------------------------------
# 6. Constructive Main Theorem (r = 4, 64 * tau <= 249 * nu)
# ---------------------------------------------------------------------------
def max_matching4(edges):
    if not edges:
        return []
    edges = list(set(edges))
    vmap = [{}, {}, {}, {}]
    em = []
    for e in edges:
        ms = []
        for p in range(4):
            if e[p] not in vmap[p]:
                vmap[p][e[p]] = 1 << len(vmap[p])
            ms.append(vmap[p][e[p]])
        em.append(tuple(ms))
    best, cur, n = [[]], [], len(edges)

    def dfs(start, u0, u1, u2, u3):
        if len(cur) > len(best[0]):
            best[0] = list(cur)
        if len(cur) + (n - start) <= len(best[0]):
            return
        for i in range(start, n):
            m0, m1, m2, m3 = em[i]
            if (u0 & m0) or (u1 & m1) or (u2 & m2) or (u3 & m3):
                continue
            cur.append(edges[i])
            dfs(i + 1, u0 | m0, u1 | m1, u2 | m2, u3 | m3)
            cur.pop()

    dfs(0, 0, 0, 0, 0)
    return best[0]


def constructive_r4_cover_249_64(edges):
    M = max_matching4(edges)
    nu = len(M)
    V_M = [{e[p] for e in M} for p in range(4)]
    H4 = [e for e in edges if e[0] not in V_M[0] and e[1] not in V_M[1] and e[2] not in V_M[2] and e[3] in V_M[3]]

    S, used = [], [set(), set(), set()]
    changed = True
    while changed:
        changed = False
        S_set = set(S)
        for m in M:
            if m in S_set:
                continue
            cand = [e for e in H4 if e[3] == m[3] and e[0] not in used[0] and e[1] not in used[1] and e[2] not in used[2]]
            mm = max_matching3([(e[0], e[1], e[2]) for e in cand])
            if len(mm) >= 3:
                S.append(m)
                for t in mm[:3]:
                    for p in range(3):
                        used[p].add(t[p])
                changed = True
                break

    S_v3 = {m[3] for m in S}
    H4_rem = [e for e in H4 if e[3] not in S_v3 and e[0] not in used[0] and e[1] not in used[1] and e[2] not in used[2]]
    triple_to_edge = {(e[0], e[1], e[2]): e for e in H4_rem}
    G4_edges = list(triple_to_edge.keys())
    G4_cov, k_G4 = constructive_r3_cover_19_7(G4_edges)
    N_star = [triple_to_edge[t] for t in max_matching3(G4_edges)]
    assert len(N_star) == k_G4

    v3_to_m = {m[3]: m for m in M}
    deg = {m: [] for m in M if m[3] not in S_v3}
    for g in N_star:
        deg[v3_to_m[g[3]]].append(g)
    M0, M1, M2 = [], [], []
    for m, gs in deg.items():
        assert len(gs) <= 2
        if len(gs) == 0:
            M0.append(m)
        elif len(gs) == 1:
            M1.append((m, gs[0]))
        else:
            M2.append((m, gs[0], gs[1]))

    a1, a2, a3 = len(M1), len(M2), len(S)
    assert k_G4 == a1 + 2 * a2

    C1 = ({(p, x) for p in range(3) for x in V_M[p]} | {(3, x) for x in S_v3} |
          {(p, x) for p in range(3) for x in used[p]} | G4_cov)
    assert is_cover(edges, C1)
    assert 7 * len(C1) <= 7 * (3 * nu + 10 * a3) + 19 * (a1 + 2 * a2)

    D = ({(p, m[p]) for m in M0 for p in range(4)} |
         {(3, m[3]) for m, _ in M1} | {(3, m[3]) for m, _, _ in M2} | {(3, m[3]) for m in S})
    H_rem = [e for e in edges if not any((p, e[p]) in D for p in range(4))]

    C_M2, covered_M2 = set(), set()
    for m, g1, g2 in M2:
        A, B = (m[0], m[1], m[2]), (g1[0], g1[1], g1[2])
        Hm = [e for e in H_rem if (e[0] == A[0] or e[1] == A[1] or e[2] == A[2]) and
                                  (e[0] == B[0] or e[1] == B[1] or e[2] == B[2]) and
                                  (e[0] == g2[0] or e[1] == g2[1] or e[2] == g2[2])]
        C_m = constructive_two_disjoint_triples_cover(Hm, A, B)
        assert len(C_m) <= 2
        C_M2 |= C_m
        covered_M2.update(Hm)

    AB_M1 = [{m[p] for m, _ in M1} | {g[p] for _, g in M1} for p in range(3)]
    M1_parts = []
    for m, g in M1:
        A, B = (m[0], m[1], m[2]), (g[0], g[1], g[2])
        Hm = [e for e in H_rem if (e[0] == A[0] or e[1] == A[1] or e[2] == A[2]) and
                                  (e[0] == B[0] or e[1] == B[1] or e[2] == B[2])]
        M1_parts.append((m, g, Hm))
    assert len(covered_M2 | {e for _, _, Hm in M1_parts for e in Hm}) == len(H_rem)

    def opt_cover(sub):
        if not sub:
            return set()
        verts = list({(p, e[p]) for e in sub for p in range(4)})
        for v in verts:
            if is_cover(sub, {v}):
                return {v}
        for i in range(len(verts)):
            for j in range(i + 1, len(verts)):
                if is_cover(sub, {verts[i], verts[j]}):
                    return {verts[i], verts[j]}
        raise AssertionError("Expected cover of size <= 2")

    C2A = set(D) | set(C_M2)
    s3 = 0
    for m, g, Hm in M1_parts:
        t = tau_exact(Hm, upper=4)
        assert t <= 3
        if t == 3:
            s3 += 1
            for p in range(3):
                C2A.add((p, m[p]))
        else:
            C2A |= opt_cover(Hm)
    assert is_cover(edges, C2A)
    assert len(C2A) <= 4 * nu - a1 - a2 - 3 * a3 + s3

    C2Bs = []
    for c in range(3):
        Cc = set(D) | set(C_M2) | {(c, x) for x in AB_M1[c]}
        for m, g, Hm in M1_parts:
            Lc = [e for e in Hm if e[c] not in AB_M1[c]]
            Cc |= opt_cover(Lc)
        assert is_cover(edges, Cc)
        C2Bs.append(Cc)
    assert sum(len(Cc) for Cc in C2Bs) <= 3 * (4 * nu - 3 * a1 - a2 - 3 * a3) + 10 * a1 - 3 * s3

    best_C = min([C1, C2A] + C2Bs, key=len)
    assert 64 * len(best_C) <= 249 * nu
    return best_C, nu, (a1, a2, a3, s3)


def main():
    verify_exact_rational_certificates()
    test_lemma3(5000)
    test_lemma4_core_intersect(10000)

    print("\n=== 4. Testing Constructive r=3 (19/7) on 500 random/adversarial 3-graphs ===")
    rng = random.Random(2026)
    for _ in range(500):
        sz = rng.choice([4, 5, 6, 7])
        edges = list({(rng.randrange(sz), rng.randrange(sz), rng.randrange(sz))
                      for _ in range(rng.randint(5, 30))})
        C, k = constructive_r3_cover_19_7(edges)
        assert 7 * len(C) <= 19 * k
    print("  [OK] Passed all 500 3-partite 3-graphs!")

    print("\n=== 5. Testing Constructive r=4 (249/64) on Truncated PG(2,3) & 500 Adversarial 4-Graphs ===")
    pg = pg23_truncated()
    for copies in [1, 2, 3]:
        H_pg = [(e[0] + 3 * c, e[1] + 3 * c, e[2] + 3 * c, e[3] + 3 * c) for c in range(copies) for e in pg]
        C, nu, stats = constructive_r4_cover_249_64(H_pg)
        assert nu == copies and 64 * len(C) <= 249 * nu
        print(f"  [OK] {copies}x truncated PG(2,3): nu={nu}, |C|={len(C)}, bound={(249 * nu) // 64}, stats={stats}")

    max_ratio = 0.0
    for tr in range(500):
        if tr % 5 == 0:
            H = list(pg) + [(e[0] + 3, e[1] + 3, e[2] + 3, e[3] + 3) for e in pg]
            for _ in range(rng.randint(1, 12)):
                H.append((rng.randrange(7), rng.randrange(7), rng.randrange(7), rng.randrange(7)))
            H = list(set(H))
        else:
            sz = rng.choice([4, 5, 6, 7])
            H = list({(rng.randrange(sz), rng.randrange(sz), rng.randrange(sz), rng.randrange(sz))
                      for _ in range(rng.randint(4, 28))})
        C, nu, _ = constructive_r4_cover_249_64(H)
        assert 64 * len(C) <= 249 * nu
        if nu > 0:
            max_ratio = max(max_ratio, len(C) / nu)
    print(f"  [OK] Passed all 500 adversarial & random 4-partite 4-graphs! Max constructive |C|/nu = {max_ratio:.4f} (bound 3.890625)")
    print("\nALL VERIFICATION CHECKS PASSED 100%!")


if __name__ == "__main__":
    main()
