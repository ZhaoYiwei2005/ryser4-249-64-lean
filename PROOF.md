# An Explicit Universal Linear Bound for $r = 4$ Ryser's Conjecture: $\tau(H) \le \frac{249}{64}\nu(H)$

## 1. Main Results

For a finite $r$-partite $r$-uniform hypergraph $H$ (with vertex parts $V_1, \dots, V_r$ and every hyperedge $e \in E(H)$ meeting each $V_i$ in a single vertex $e_i \in V_i$), let $\nu(H)$ denote its matching number (maximum number of pairwise vertex-disjoint hyperedges) and $\tau(H)$ its transversal / vertex-cover number (minimum number of vertices meeting every hyperedge). Ryser's Conjecture (1967) posits that $\tau(H) \le (r - 1)\nu(H)$.

For $r = 4$, Haxell and Scott (2012) proved $\tau(H) \le (4 - \varepsilon)\nu(H)$ for a tiny non-explicit $\varepsilon > 0$. We prove the first strong, explicit, purely combinatorial universal linear bound for **all** $\nu \ge 0$, completely formalized and unconditionally verified in Lean 4 + Mathlib (zero `sorry`, zero `admit`, zero custom axioms):

- **Theorem 1 (Main Unconditional Bound, `Ryser4.ryser4_universal_bound`):**
  For every finite 4-partite 4-uniform hypergraph $H$,
  $$64\,\tau(H) \le 249\,\nu(H) \qquad \left(\tau(H) \le \frac{249}{64}\,\nu(H) = 3.890625\,\nu(H)\right).$$
- **Theorem 2 (Parametric Master Theorem, `Ryser4.ryser4_parametric_bound`):**
  If every finite 3-partite 3-uniform hypergraph $G$ satisfies $q_3\,\tau(G) \le p_3\,\nu(G)$ with $10 q_3 \le 9 p_3$ (i.e., $c_3 = p_3/q_3 \ge \frac{10}{9}$), then every finite 4-partite 4-uniform hypergraph $H$ satisfies
  $$(3 p_3 + q_3)\,\tau(H) \le (12 p_3 + 3 q_3)\,\nu(H) \qquad \left(\tau(H) \le \frac{12 c_3 + 3}{3 c_3 + 1}\,\nu(H)\right).$$
- **Corollary 3 (Conditional on Aharoni's $r = 3$ Theorem, `Ryser4.ryser4_given_aharoni`):**
  Taking Aharoni's theorem ($\tau(G) \le 2\nu(G)$ for $r = 3$, proved via topological Hall) as an explicit hypothesis parameter $p_3 = 2, q_3 = 1$, every finite 4-partite 4-uniform hypergraph $H$ satisfies
  $$7\,\tau(H) \le 27\,\nu(H) \qquad \left(\tau(H) \le \frac{27}{7}\,\nu(H) \approx 3.85714\,\nu(H)\right).$$
- **Theorem 4 (Elementary $r = 3$ Universal Bound, `Ryser4.ryser3_elementary_bound`):**
  Using only König's theorem (zero topology), every finite 3-partite 3-uniform hypergraph $G$ satisfies
  $$7\,\tau(G) \le 19\,\nu(G) \qquad \left(\tau(G) \le \frac{19}{7}\,\nu(G) \approx 2.71429\,\nu(G)\right).$$
- **Corollary 5 (Gyárfás's $(4,1)$ Theorem, `Ryser4.gyarfas_4_1`):**
  As a 5-line corollary of our Two-Disjoint-Triples Lemma, every intersecting ($\nu(H) \le 1$) finite 4-partite 4-uniform hypergraph satisfies $\tau(H) \le 3$.

---

## 2. Proof Architecture & Key Innovations

Notice why naive vertex-deletion induction fails: Clow, Haxell, and Mohar (2025) disproved the Lovász deletion conjecture even at $r = 3$. Our proof uses **zero induction on $\nu$** and **zero topological machinery**. Instead, it fixes a single global maximum matching $M$ of size $\nu$ and combines:

1. **Exhaustive disjoint-petal packing** on type-1 edges $H_r(M)$ meeting $M$ only in the last part $V_r$, followed by applying a rank-$(r-1)$ bound on the projected hypergraph $G_r = \pi_{1,\dots,r-1}(H_r^{\text{rem}})$.
2. **Cover 1 (Projection Cover):** covers all of $H$ via $V_1(M) \cup \dots \cup V_{r-1}(M)$, the packed petals, and a minimum cover of $G_r$.
3. **Cover 2 (Replacement-Pool Residual Cover):** starts with $D = V(M_0) \cup V_r(M \setminus M_0)$ and analyzes the residual edges $H_{\text{rem}} = H - D$, which are forced by matching maximality to hit all disjoint triples of some $m \in M_1 \cup M_2$.
4. **Two-Disjoint-Triples Lemma (Lemma 3):** handles every degree-2 slice $H^{(m)}$ ($m \in M_2$) with $\tau(H^{(m)}) \le 2$.
5. **One-Pair Local Lemma (Lemma 4) + $\frac{8}{3}p$ Residual Theorem (Lemma 5):** proves a sharp leakage dichotomy on the degree-1 slices $H^{(m)}$ ($m \in M_1$) — if $\tau(H^{(m)}) = 3$, then the three coordinate-leakage slices $L_1, L_2, L_3$ satisfy $\tau(L_1) + \tau(L_2) + \tau(L_3) \le 1$ (versus $\le 4$ unconditionally) — yielding $3\,\tau(H_{M_1}) \le 8|M_1|$ by averaging across 4 explicit covers.

---

## 3. Complete Mathematical Proof

### Lemma 1 (König's Theorem, `Ryser4/Konig.lean`)
For every finite 2-partite 2-uniform hypergraph (bipartite graph) $B$, $\tau(B) = \nu(B)$.

*Proof.* Take a minimum vertex cover $C = (C_1, C_2)$ of $B$ with $|C_1| + |C_2| = \tau(B)$. For each $a \in C_1$, set $N_1(a) = \{b \in V_2 \setminus C_2 : (a,b) \in B\}$. For any $S \subseteq C_1$ and $T = \bigcup_{a \in S} N_1(a)$, the pair $(C_1 \setminus S, C_2 \cup T)$ covers $B$, so minimality of $C$ gives $|C_1| + |C_2| \le (|C_1| - |S|) + (|C_2| + |T|)$, hence $|S| \le |T|$. By Hall's Marriage Theorem, there is an injective matching $M_1$ from $C_1$ into $V_2 \setminus C_2$. Symmetrically, Hall's theorem gives an injective matching $M_2$ from $C_2$ into $V_1 \setminus C_1$. Every edge of $M_1$ lies in $C_1 \times (V_2 \setminus C_2)$ and every edge of $M_2$ lies in $(V_1 \setminus C_1) \times C_2$, so $M_1 \cup M_2$ is a matching of size $|C_1| + |C_2| = \tau(B)$. Thus $\tau(B) \le \nu(B)$; the reverse inequality is trivial. $\square$

---

### Lemma 2 (Elementary $r = 3$ Bound: $7\tau(G) \le 19\nu(G)$, `Ryser4/Rank3.lean`)
Let $G$ be a finite 3-partite 3-uniform hypergraph and $M$ a maximum matching of size $k = \nu(G)$. Define
$$H_3 = \{e \in E(G) : e_1 \notin V_1(M),\ e_2 \notin V_2(M),\ e_3 \in V_3(M)\}.$$
Choose a maximum-cardinality subset $R \subseteq H_3$ whose edges are pairwise disjoint on $V_1 \sqcup V_2$ and such that every $m \in M$ receives either $0$ or $2$ edges of $R$ with $v_3 = m_3$. Let $S = \{m \in M : |R(m)| = 2\}$ have size $a_2 = |S|$, so $|R| = 2 a_2$.

Set $H_3^{\text{rem}} = \{e \in H_3 : e_3 \notin V_3(S),\ e_1 \notin V_1(R),\ e_2 \notin V_2(R)\}$. By maximality of $|R|$, no two $(V_1, V_2)$-disjoint edges of $H_3^{\text{rem}}$ share the same $V_3$-vertex. Apply Lemma 1 (König) to the projected bipartite graph $B = \pi_{12}(H_3^{\text{rem}})$ to obtain a maximum matching $N_B$ and a minimum cover $C_B$ with $|C_B| \le |N_B| =: a_1$. Lift $N_B$ to $N^* \subseteq H_3^{\text{rem}}$ of size $a_1$. Since edges of $N^*$ are pairwise $(V_1, V_2)$-disjoint, their $V_3$-vertices are all distinct, matching a subset $M_1 \subseteq M \setminus S$ of size $a_1$. Set $M_0 = M \setminus (S \cup M_1)$, so $|M_0| + a_1 + a_2 = k$.

- **Cover 1:** $C_1 = V_1(M) \cup V_2(M) \cup V_1(R) \cup V_2(R) \cup V_3(S) \cup C_B$. Every edge $e \in G$ missing $V_1(M) \cup V_2(M)$ must hit $V_3(M)$ (by maximality of $M$), hence lies in $H_3$; if it misses $V_3(S) \cup V_{12}(R)$ it lies in $H_3^{\text{rem}}$ and is covered by $C_B$. Thus
  $$\tau(G) \le |C_1| \le 2k + a_1 + 5 a_2.$$
- **Cover 2:** Let $D = V_1(M_0) \cup V_2(M_0) \cup V_3(M)$ (size $\le 2|M_0| + k = 3k - 2a_1 - 2a_2$). Every edge $e \in G_{\text{rem}} = G - D$ must hit both $(m_1, m_2)$ and $(g_{m,1}, g_{m,2})$ for some $m \in M_1$ with matched edge $g_m \in N^*$ (otherwise, for every $m \in S$, pigeonhole leaves one of $\{m, r_1(m), r_2(m)\}$ disjoint from $e$; for every $m \in M_1$, one of $\{m, g_m\}$ is disjoint from $e$; for every $m \in M_0$, $m$ is disjoint from $e$ — yielding a matching of size $k + 1$ with $e$). For each $m \in M_1$, every edge $f$ in the slice $H^{(m)}$ has $(f_1, f_2) \in \{(m_1, g_{m,2}), (g_{m,1}, m_2)\}$. Thus $H^{(m)}$ is intersecting (two disjoint edges in $H^{(m)}$ would replace $m$ in $M$ to give a matching of size $k + 1$), which forces $\tau(H^{(m)}) \le 1$ (either $\{m_1\}$, $\{g_{m,1}\}$, or the unique forced $V_3$-vertex). Hence
  $$\tau(G) + a_1 + 2 a_2 \le |D| + |M_1| + a_1 + 2 a_2 \le 3k.$$
- **Exact rational combination** ($w_1 = \frac{2}{7}, w_2 = \frac{5}{7}$):
  $$7\,\tau(G) = 2\,\tau(G) + 5\,\tau(G) \le 2(2k + a_1 + 5a_2) + 5(3k - a_1 - 2a_2) = 19k - 3a_1 \le 19k. \qquad \square$$

---

### Lemma 3 (Two-Disjoint-Triples Lemma, `Ryser4/TwoDisjointTriples.lean`)
Let $H$ be a finite intersecting 4-partite 4-uniform hypergraph in which every edge hits both of two disjoint triples $A = (a_1, a_2, a_3)$ and $B = (b_1, b_2, b_3)$ ($a_c \ne b_c$ for $c = 1, 2, 3$). Then $\tau(H) \le 2$.

*Proof.* If any same-coordinate pair $\{a_c, b_c\}$ ($c \in \{1, 2, 3\}$) covers $H$, we are done. Otherwise, define the six single-outside-vertex classes:
- $P_{12}: (a_1, b_2, x_3, *)$, $P_{23}: (x_1, a_2, b_3, *)$, $P_{31}: (b_1, x_2, a_3, *)$ ($x_c \notin \{a_c, b_c\}$);
- $Q_{13}: (a_1, x_2, b_3, *)$, $Q_{32}: (x_1, b_2, a_3, *)$, $Q_{21}: (b_1, a_2, x_3, *)$ ($x_c \notin \{a_c, b_c\}$).

Failing all three $\{a_c, b_c\}$ gives nonempty witnesses in $P_{23} \cup Q_{32}$, $P_{31} \cup Q_{13}$, and $P_{12} \cup Q_{21}$. By swapping $A \leftrightarrow B$ (which swaps $P \leftrightarrow Q$) and cyclically rotating $(1, 2, 3)$, it suffices to treat two normalized cases:

1. **Case 1 ($P_{12}, P_{23}, P_{31}$ all nonempty):** Since $P_{12}, P_{23}, P_{31}$ are pairwise disjoint on $V_1 \sqcup V_2 \sqcup V_3$, all edges in $P_{12} \cup P_{23} \cup P_{31}$ share one $V_4$-vertex $z_4$. Every double-hit edge ($v_c \in \{a_c, b_c\}$ for all $c$) misses at least one of $P_{12}, P_{23}, P_{31}$ on $V_1 \sqcup V_2 \sqcup V_3$, so it also has $v_4 = z_4$. Every edge missing $z_4$ thus lies in $Q_{13} \cup Q_{32} \cup Q_{21}$. If at most one $Q$-class appears outside $z_4$, then $\{z_4, a_1\}$, $\{z_4, b_2\}$, or $\{z_4, b_1\}$ covers $H$. If at least two $Q$-classes appear outside $z_4$, pairwise $V_{123}$-disjointness of the $Q$-classes forces all edges missing $z_4$ to share a single $w_4$, so $\{z_4, w_4\}$ covers $H$.
2. **Case 2 ($P_{12}, P_{23}, Q_{13}$ nonempty and $P_{31} = \emptyset$):** Pick $p_1 \in P_{12}$, $p_2 \in P_{23}$, $q_3 \in Q_{13}$; then $p_{1,4} = p_{2,4} =: z_4$. Every edge missing $\{z_4, b_3\}$ must lie in $Q_{32} \cup Q_{21}$ (all double-hit edges with $v_3 = a_3$ miss $p_1$ or $p_2$ on $V_{123}$, hence hit $z_4$).
   - If neither $Q_{32}$ nor $Q_{21}$ has an edge missing $z_4$, then $\{b_3, z_4\}$ covers $H$.
   - If $\exists q_2 \in Q_{32}$ with $w_4 := q_{2,4} \ne z_4$, then intersecting $q_3$ forces $q_{3,4} = w_4$ and every edge of $Q_{13} \cup Q_{32} \cup Q_{21}$ to have $v_4 = w_4$. If $Q_{21} \ne \emptyset$, every double-hit edge misses one of $p_1, p_2, q_2, q_1$ on $V_{123}$, so $\{z_4, w_4\}$ covers $H$. If $Q_{21} = \emptyset$, the only possible edge missing $\{b_2, b_3\}$ is $(b_1, a_2, a_3, t_4)$, which misses $p_1$ ($\Rightarrow t_4 = z_4$) and misses $q_3$ ($\Rightarrow t_4 = w_4$), impossible; so $\{b_2, b_3\}$ covers $H$.
   - If $Q_{32}$ has no edge missing $z_4$ and $\exists q_1 \in Q_{21}$ with $w_4 := q_{1,4} \ne z_4$, then $q_{3,4} = w_4$ and $Q_{32} = \emptyset$ (any $Q_{32}$-edge misses $q_3$ on $V_{123}$, forcing $v_4 = w_4 \ne z_4$). The only possible edge missing $\{a_1, a_2\}$ is $(b_1, b_2, a_3, t_4)$, which misses $p_2$ ($\Rightarrow t_4 = z_4$) and $q_3$ ($\Rightarrow t_4 = w_4$), impossible; so $\{a_1, a_2\}$ covers $H$. $\square$

**Proof of Corollary 5 (Gyárfás $(4,1)$):** If $H \ne \emptyset$ has $\nu(H) \le 1$, pick $e_0 \in H$. If $\{e_{0,1}, e_{0,2}, e_{0,3}\}$ covers $H$, $\tau(H) \le 3$. Else $\exists e_1 \in H$ disjoint from $e_0$ on $V_1 \sqcup V_2 \sqcup V_3$, so $e_{1,4} = e_{0,4}$. Every edge of $H' = H - \{e_{0,4}\}$ hits both $(e_{0,1}, e_{0,2}, e_{0,3})$ and $(e_{1,1}, e_{1,2}, e_{1,3})$, so $\tau(H') \le 2$ by Lemma 3, giving $\tau(H) \le \tau(H') + 1 \le 3$. $\square$

---

### Lemma 4 (One-Pair Local Lemma, `Ryser4/OnePairLocal.lean`)
Let $A = (a_1, a_2, a_3)$ and $B = (b_1, b_2, b_3)$ be disjoint triples, and let $U_c \subseteq V_c$ contain $\{a_c, b_c\}$ ($c \in \{1, 2, 3\}$). Let $H$ be a finite 4-partite 4-uniform hypergraph such that:
1. Every $e \in H$ hits both $A$ and $B$.
2. **(Core-Intersection Property):** Every edge $e \in H$ that is either a double-hit edge ($e_c \in \{a_c, b_c\}$ for all $c \in \{1,2,3\}$) or leaves $U_1 \times U_2 \times U_3$ ($e_c \notin U_c$ for some $c$) intersects **every** edge of $H$.

Let $L_c = \{e \in H : e_c \notin U_c\}$ for $c \in \{1, 2, 3\}$. Then:
- **(b)** Always, $\tau(L_1) + \tau(L_2) + \tau(L_3) \le 4$.
- **(a)** If $\tau(H) \ge 3$, then $\tau(L_1) + \tau(L_2) + \tau(L_3) \le 1$.

*Proof.*
- **Part (b):** Each $L_c$ is covered by $\{a_{c'}, b_{c'}\}$ ($c' \ne c$), so $\tau(L_c) \le 2$. We show at most one $\tau(L_c)$ equals $2$. Suppose $\tau(L_1) \ge 2$. Every edge of $L_1$ has $(v_2, v_3) \in \{(a_2, b_3), (b_2, a_3)\}$. Since neither $\{a_2\}$, $\{b_2\}$, nor any single $V_4$-vertex covers $L_1$, there exist $e^+ = (x_1, a_2, b_3, z_4) \in L_1$ and $e^- = (x_1, b_2, a_3, w_4) \in L_1$ with $z_4 \ne w_4$ (their $V_1$-coordinates must coincide since $e^+, e^-$ intersect). Since $\{x_1\}$ does not cover $L_1$, pick $e' \in L_1$ with $e'_1 \ne x_1$. WLOG $e' = (x'_1, a_2, b_3, u_4)$; intersecting $e^-$ forces $u_4 = w_4$. Any edge $f = (b_1, y_2, a_3, s_4) \in L_2$ must intersect $e^+$ ($\Rightarrow s_4 = z_4$) and $e'$ ($\Rightarrow s_4 = w_4$), contradiction. Hence every edge of $L_2$ has $f_1 = a_1$, so $\tau(L_2) \le 1$. By cyclic symmetry, $\tau(L_1) \ge 2 \implies \tau(L_2), \tau(L_3) \le 1$, so $\sum_c \tau(L_c) \le 2 + 1 + 1 = 4$.

- **Part (a):** Assume $\tau(H) \ge 3$.
  - *Step 1 ($\tau(L_c) \le 1$ for each $c$):* By symmetry suppose $\tau(L_1) \ge 2$, and take $e^+ = (x_1, a_2, b_3, z_4), e^- = (x_1, b_2, a_3, w_4) \in L_1$ with $z_4 \ne w_4$. Every non-core edge $h \in H$ ($h_1 \in U_1$ and $h \notin D_*$) intersects $e^+, e^-$ and cannot hit $x_1$ or be double-hit, forcing $h_4 \in \{z_4, w_4\}$. Since $\{z_4, w_4\}$ fails to cover $H$, pick $h^* \in H$ with $h^*_4 = u_4 \notin \{z_4, w_4\}$.
    - If $h^*_1 = x_1$ (WLOG $h^* = (x_1, a_2, b_3, u_4)$): intersecting $h^*$ and $e^-$ forces every non-core edge $h$ to have $h_4 \in \{u_4, w_4\} \cap \{z_4, w_4\} = \{w_4\}$. Then all non-core edges share $w_4$, and every core edge intersects all of $H$, making $H$ intersecting; Lemma 3 gives $\tau(H) \le 2$, contradiction.
    - If $h^*_1 \ne x_1$: intersecting $e^+, e^-$ forces $h^* \in D_*$, WLOG $h^* = (b_1, a_2, a_3, u_4)$. Since $\{a_2, a_3\}$ fails to cover $H$, pick $q \in H$ missing $\{a_2, a_3\}$; hitting $A$ gives $q_1 = a_1$, hitting $h^*$ gives $q_4 = u_4$, and hitting $e^+, e^-$ gives $q = (a_1, b_2, b_3, u_4) \in D_*$. Now $\{a_2, b_2\}$ covers $H$: any $r \in H$ missing $\{a_2, b_2\}$ has $(r_1, r_3) = (a_1, b_3)$ (missing $e^-$ and $h^*$ on $V_{123}$, forcing $r_4 = w_4 = u_4$, impossible) or $(b_1, a_3)$ (missing $e^+$ and $q$ on $V_{123}$, forcing $r_4 = z_4 = u_4$, impossible). Contradiction.
  - *Step 2 (at most one $L_c$ is nonempty):* By symmetry suppose $e_1 \in L_1$ and $e_2 \in L_2$. WLOG (swapping $A \leftrightarrow B$) $e_1 = (x_1, a_2, b_3, z_4)$.
    - *Subcase 2b ($e_2 = (a_1, y_2, b_3, w_4)$):* Every $h \in H$ with $h_3 \ne b_3$ intersects $e_1, e_2$ and hits $A, B$, forcing $h_4 \in \{z_4, w_4\}$ (else $(h_1, h_2) \in \{(a_1, a_2), (x_1, y_2)\}$, impossible). Thus $z_4 \ne w_4$ (else $\{b_3, z_4\}$ covers $H$), and every $h \in H$ with $h_3 \ne b_3$ lies in one of four types:
      $Z_1: (a_1, b_2, *, z_4)$, $Z_2: (b_1, y_2, a_3, z_4) \in L_2$, $W_1: (b_1, a_2, *, w_4)$, $W_2: (x_1, b_2, a_3, w_4) \in L_1$.
      Since $\{z_4, w_4\}$ fails, pick $h^* \in H$ with $h^*_4 \notin \{z_4, w_4\}$; then $h^*_3 = b_3$, so $h^*_1 = a_1$ or $h^*_2 = a_2$. WLOG $h^*_1 = a_1$ (symmetric if $h^*_2 = a_2$).
      - If $W_2 \ne \emptyset$: intersecting $w_2 \in W_2$ forces $h^*_2 = b_2$, so $h^* = (a_1, b_2, b_3, h^*_4) \in D_*$. Then $h^*$ is disjoint from every edge in $W_1 \cup Z_2$, forcing $W_1 = Z_2 = \emptyset$; hence $\{b_2, b_3\}$ covers $H$, contradiction.
      - If $W_2 = \emptyset$: $\{a_1, a_2\}$ covers all edges with $h_3 = b_3$ and all of $Z_1 \cup W_1$, so failing $\{a_1, a_2\}$ forces $\exists z_2 \in Z_2$. Intersecting $z_2$ forces $h^*_2 = y_2$, so $h^* \in L_2$. Then $h^*$ is disjoint from all of $W_1$, forcing $W_1 = \emptyset$; hence $\{b_3, z_4\}$ covers $H$, contradiction.
    - *Subcase 2a ($e_2 = (b_1, y_2, a_3, w_4)$):* Intersecting $e_1$ forces $w_4 = z_4$. Since $\{b_1, z_4\}$ fails to cover $H$, pick $r \in H$ with $r_1 \ne b_1, r_4 \ne z_4$. Intersecting $e_2$ gives $r_2 = y_2 \lor r_3 = a_3$, and intersecting $e_1$ gives $r_1 = x_1 \lor r_2 = a_2 \lor r_3 = b_3$. The two viable combinations are $r = (a_1, y_2, b_3, r_4) \in L_2$ (pair $(e_1, r)$ is Subcase 2b!) and $r = (x_1, b_2, a_3, r_4) \in L_1$ (pair $(r, e_2)$ is Subcase 2b with $A \leftrightarrow B$ swapped!). Contradiction. $\square$

---

### Lemma 5 ($\frac{8}{3}p$ Residual Theorem, `Ryser4/Residual.lean`)
Suppose $H \subseteq \bigcup_{i \in I} H_i$ ($|I| = p$), where each $H_i$ hits disjoint triples $(A_i, B_i)$ and satisfies `CoreIntersect` with respect to $U_c = \bigcup_{i \in I} \{a_{i,c}, b_{i,c}\}$ ($|U_c| \le 2p$, $c \in \{1, 2, 3\}$). Then $3\,\tau(H) \le 8p$.

*Proof.* Partition $I = S_3 \sqcup S_2$ where $S_3 = \{i \in I : \tau(H_i) \ge 3\}$ (size $s_3$).
- **Cover A:** Since $\tau(H_i) \le 3$ (covered by $A_i$), $\tau(H) \le \sum_{i \in I} \tau(H_i) \le 3 s_3 + 2(p - s_3) = 2p + s_3$.
- **Covers $B_1, B_2, B_3$:** For each $c \in \{1, 2, 3\}$, taking $U_c$ plus minimum covers of $L_c(i) = \{e \in H_i : e_c \notin U_c\}$ covers $H$:
  $$\tau(H) \le |U_c| + \sum_{i \in I} \tau(L_c(i)) \le 2p + \sum_{i \in I} \tau(L_c(i)).$$
  Summing over $c = 1, 2, 3$ and applying Lemma 4(a) on $S_3$ and Lemma 4(b) on $S_2$:
  $$3\,\tau(H) \le 6p + s_3 + 4(p - s_3) = 10p - 3 s_3.$$
- **Exact rational combination** ($w_A = \frac{1}{2}, w_B = \frac{1}{2}$):
  $$6\,\tau(H) = 3\,\tau(H) + 3\,\tau(H) \le 3(2p + s_3) + (10p - 3 s_3) = 16p \implies 3\,\tau(H) \le 8p. \qquad \square$$

---

### Theorem 2 & Theorem 1 (Parametric Master Theorem & Unconditional $\frac{249}{64}\nu$ Bound, `Ryser4/Main.lean`)
Fix a maximum matching $M$ of $H$ of size $\nu = \nu(H)$. Let
$$H_4 = \{e \in E(H) : e_1 \notin V_1(M),\ e_2 \notin V_2(M),\ e_3 \notin V_3(M),\ e_4 \in V_4(M)\}.$$
Choose a maximum-cardinality subset $R \subseteq H_4$ whose edges are pairwise disjoint on $V_1 \sqcup V_2 \sqcup V_3$ and such that each $m \in M$ receives $0$ or $3$ edges of $R$ with $v_4 = m_4$. Let $S = \{m \in M : |R(m)| = 3\}$ of size $a_3 = |S|$, so $|R| = 3 a_3$.

Set $H_4^{\text{rem}} = \{e \in H_4 : e_4 \notin V_4(S),\ e_1 \notin V_1(R),\ e_2 \notin V_2(R),\ e_3 \notin V_3(R)\}$ and project to the 3-partite 3-graph $G_4 = \pi_{123}(H_4^{\text{rem}})$. Lift a maximum matching $N_G$ of $G_4$ to $N^* \subseteq H_4^{\text{rem}}$ of size $\nu(G_4)$. By maximality of $|R|$, each $m \in M \setminus S$ has fiber size $|\text{fib}(m)| = |\{g \in N^* : g_4 = m_4\}| \in \{0, 1, 2\}$, partitioning $M \setminus S = M_0 \sqcup M_1 \sqcup M_2$ of sizes $a_0, a_1, a_2$ with $a_0 + a_1 + a_2 + a_3 = \nu$ and $\nu(G_4) = a_1 + 2 a_2$.

- **Cover 1:** $C_1 = V_{123}(M) \cup V_{123}(R) \cup V_4(S) \cup C(G_4)$, where $C(G_4)$ is a minimum cover of $G_4$. By maximality of $M$, $C_1$ covers $H$, with $|C_1| \le 3\nu + 10 a_3 + \tau(G_4)$. Using $q_3\,\tau(G_4) \le p_3\,\nu(G_4) = p_3(a_1 + 2a_2)$:
  $$q_3\,\tau(H) \le 3 q_3\,\nu + p_3\,a_1 + 2 p_3\,a_2 + 10 q_3\,a_3.$$
- **Cover 2:** Define the replacement pool $\text{pool}(m)$ for each $m \in M$: $\{m\} \cup R(m)$ (size 4) for $m \in S$; $\{m\} \cup \text{fib}(m)$ (size 3) for $m \in M_2$; $\{m\} \cup \text{fib}(m)$ (size 2) for $m \in M_1$; $\{m\}$ (size 1) for $m \in M_0$. All edges in $\text{pool}(m)$ are pairwise $V_{123}$-disjoint, and edges from distinct $\text{pool}(m_1), \text{pool}(m_2)$ are pairwise vertex-disjoint across all 4 parts.
  Let $D = V_{123}(M_0) \cup V_4(M)$ (size $\le 3 a_0 + \nu = 4\nu - 3 a_1 - 3 a_2 - 3 a_3$) and $H_{\text{rem}} = H - D$.
  1. Every $e \in H_{\text{rem}}$ must hit all triples of $\text{pool}(m)$ for some $m \in M_1 \cup M_2$ (otherwise pigeonhole selects one $r(m) \in \text{pool}(m)$ disjoint from $e$ for every $m \in M$ — since $3 < 4$ on $S$ — giving a matching of size $\nu + 1$).
  2. For each $m \in M_2$, every $f \in H^{(m)}$ hits all 3 disjoint triples of $\text{pool}(m)$, so all 3 of its $V_{123}$-vertices lie inside $\text{pool}(m)$. Thus two disjoint edges $f_1, f_2 \in H^{(m)}$ would replace $m$ in $M$ to give a matching of size $\nu + 1$, impossible. Hence $H^{(m)}$ is intersecting and Lemma 3 yields $\tau(H^{(m)}) \le 2$, so $\tau(H_{M_2}) \le 2 a_2$.
  3. For each $m \in M_1$, every $e, f \in H^{(m)}$ uses at most 1 vertex outside $\text{pool}(m)$. If $e$ is a double-hit edge on $\text{pool}(m)$ or has some $e_c \notin U_c = V_c(\bigcup_{m' \in M_1} \text{pool}(m'))$, then $e$ has $0$ vertices in $U \setminus \text{pool}(m)$. Thus if $e, f$ were disjoint, pigeonhole selects an edge $r(m') \in \text{pool}(m')$ disjoint from both $e$ and $f$ for every $m' \in M \setminus \{m\}$ ($2 < 4$ on $S$, $2 < 3$ on $M_2$, $1 < 2$ on $M_1 \setminus \{m\}$, and $m' \in M_0$ is in $D$), giving a matching of size $\nu + 1$, impossible! Thus every $H^{(m)}$ ($m \in M_1$) satisfies `CoreIntersect`, and Lemma 5 yields $3\,\tau(H_{M_1}) \le 8 a_1$.
  Combining $D$, $H_{M_2}$, and $H_{M_1}$:
  $$3\,\tau(H) \le 3|D| + 6 a_2 + 8 a_1 \implies 3\,\tau(H) + a_1 + 3 a_2 + 9 a_3 \le 12\,\nu.$$
- **Exact rational combination:** Adding $1 \times (\text{Cover 1})$ and $p_3 \times (\text{Cover 2})$, using $10 q_3 \le 9 p_3$:
  $$(3 p_3 + q_3)\,\tau(H) + p_3\,a_2 + (9 p_3 - 10 q_3)\,a_3 \le (12 p_3 + 3 q_3)\,\nu \implies (3 p_3 + q_3)\,\tau(H) \le (12 p_3 + 3 q_3)\,\nu.$$
  - Plugging in $(p_3, q_3) = (19, 7)$ from Lemma 2 (exact weights $\frac{7}{64}$ and $\frac{57}{64}$): **$64\,\tau(H) \le 249\,\nu(H)$**.
  - Plugging in $(p_3, q_3) = (2, 1)$ from Aharoni (exact weights $\frac{1}{7}$ and $\frac{6}{7}$): **$7\,\tau(H) \le 27\,\nu(H)$**. $\square$

---

## 4. Lean 4 Formalization Map

| Mathematical Result | Lean 4 Module | Theorem Name |
|---|---|---|
| Core definitions (`HGraph2/3/4`, `nu`, `tau`, `Cover`) | `Ryser4/Defs.lean` | `nu4`, `tau4`, `Cover4.card_toSumFinset` |
| Lemma 1 (König's theorem via Hall) | `Ryser4/Konig.lean` | `Ryser4.konig_eq` |
| Lemma 2 ($r = 3$: $7\tau \le 19\nu$) | `Ryser4/Rank3.lean` | `Ryser4.ryser3_elementary_bound` |
| Lemma 3 (Two-Disjoint-Triples: $\tau \le 2$) | `Ryser4/TwoDisjointTriples.lean` | `Ryser4.two_disjoint_triples` |
| Corollary 5 (Gyárfás $(4,1)$: $\tau \le 3$) | `Ryser4/TwoDisjointTriples.lean` | `Ryser4.gyarfas_4_1` |
| Lemma 4 (One-Pair Local Lemma) | `Ryser4/OnePairLocal.lean` | `Ryser4.one_pair_local_tau3`, `one_pair_local_general` |
| Lemma 5 ($\frac{8}{3}p$ Residual Theorem) | `Ryser4/Residual.lean` | `Ryser4.residual_eight_thirds` |
| Theorem 2 (Parametric Master Theorem) | `Ryser4/Main.lean` | `Ryser4.ryser4_parametric_bound` |
| Theorem 1 (Unconditional $64\tau \le 249\nu$) | `Ryser4/Main.lean` | `Ryser4.ryser4_universal_bound` |
| Corollary 3 (Aharoni-conditional $7\tau \le 27\nu$) | `Ryser4/Main.lean` | `Ryser4.ryser4_given_aharoni` |
