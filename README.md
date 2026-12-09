# Ryser's Conjecture ($r = 4$): Unconditional Universal Linear Bound $\tau(H) \le \frac{249}{64}\nu(H)$ in Lean 4

A self-contained, zero-`sorry`, zero-custom-axiom **Lean 4 + Mathlib** formalization proving an explicit universal linear bound for $r = 4$ Ryser's Conjecture across **all** finite 4-partite 4-uniform hypergraphs $H$ and all matching numbers $\nu(H) \ge 0$.

## Main Verified Theorems

| Theorem | Statement | Lean Identifier |
|---|---|---|
| **Main Unconditional Bound ($r = 4$)** | $64\,\tau(H) \le 249\,\nu(H)$ ($\tau \le 3.890625\,\nu$) | `Ryser4.ryser4_universal_bound` |
| **Parametric Master Theorem ($r = 4$)** | $(q_3\tau_3 \le p_3\nu_3 \land 10 q_3 \le 9 p_3) \implies (3p_3+q_3)\tau_4 \le (12p_3+3q_3)\nu_4$ | `Ryser4.ryser4_parametric_bound` |
| **Aharoni-Conditional Corollary ($r = 4$)** | $(\forall G,\, \tau_3(G) \le 2\nu_3(G)) \implies 7\,\tau(H) \le 27\,\nu(H)$ ($\tau \le 3.85714\,\nu$) | `Ryser4.ryser4_given_aharoni` |
| **Elementary $r = 3$ Bound (zero topology)** | $7\,\tau(G) \le 19\,\nu(G)$ ($\tau \le 2.71429\,\nu$) | `Ryser4.ryser3_elementary_bound` |
| **Two-Disjoint-Triples Lemma** | Intersecting $H$ hitting two disjoint triples $A, B \implies \tau(H) \le 2$ | `Ryser4.two_disjoint_triples` |
| **Gyárfás's $(4,1)$ Theorem** | $\nu(H) \le 1 \implies \tau(H) \le 3$ | `Ryser4.gyarfas_4_1` |
| **One-Pair Local Lemma** | Always $\sum_{c=1}^3 \tau(L_c) \le 4$; if $\tau(H) \ge 3$ then $\sum_{c=1}^3 \tau(L_c) \le 1$ | `Ryser4.one_pair_local_tau3` |
| **$\frac{8}{3}p$ Residual Theorem** | $3\,\tau(H_{\text{rem}}) \le 8p$ | `Ryser4.residual_eight_thirds` |
| **König's Theorem (via finite Hall)** | $\tau(B) = \nu(B)$ for finite bipartite graphs | `Ryser4.konig_eq` |

## Repository Structure

- `PROOF.md` — Complete, self-contained human-readable mathematical proof with exact rational Farkas certificates.
- `Ryser4/Defs.lean` — Finite $r$-partite $r$-uniform hypergraphs (`HGraph2`, `HGraph3`, `HGraph4`), matchings, `nu`, `tau`, and canonical equivalence between 4-part covers and `Finset (α ⊕ β ⊕ γ ⊕ δ)`.
- `Ryser4/Konig.lean` — König's theorem derived from Mathlib's finite Hall's Marriage Theorem.
- `Ryser4/Rank3.lean` — Elementary $7\tau \le 19\nu$ bound for $r = 3$.
- `Ryser4/TwoDisjointTriples.lean` — Two-Disjoint-Triples Lemma and Gyárfás's $(4,1)$ theorem.
- `Ryser4/OnePairLocal.lean` — One-Pair Local Lemma (leakage dichotomy under `CoreIntersect`).
- `Ryser4/Residual.lean` — $\frac{8}{3}p$ Residual Hypergraph Theorem.
- `Ryser4/Main.lean` — Parametric Master Theorem, unconditional `64 * tau4 H ≤ 249 * nu4 H`, and Aharoni-conditional `7 * tau4 H ≤ 27 * nu4 H`.
- `scripts/axiom_check.lean` — Prints `#print axioms` for every main theorem.
- `scripts/verify_proof.py` — Standalone Python 3 exact rational certificate & adversarial test suite (stdlib only).

## Verification Commands

```bash
# Build and type-check the entire Lean 4 formalization
lake build

# Audit axioms (all theorems depend solely on propext, Classical.choice, Quot.sound)
lake env lean scripts/axiom_check.lean

# Run the standalone Python exact-rational and adversarial verification suite
python3 scripts/verify_proof.py
```
