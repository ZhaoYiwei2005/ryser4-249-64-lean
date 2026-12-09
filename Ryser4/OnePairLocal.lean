import Ryser4.TwoDisjointTriples

/-!
# The One-Pair Local Lemma (Lemma 4)

Let `A = (a₁, a₂, a₃)` and `B = (b₁, b₂, b₃)` be vertex-disjoint triples, and let
`U₁, U₂, U₃` be vertex sets containing `{a₁, b₁}, {a₂, b₂}, {a₃, b₃}` respectively.
Let `H` be a finite 4-partite 4-uniform hypergraph in which:
  1. Every edge hits both `A` and `B`.
  2. Every "core" edge (either a double-hit edge with `e_c ∈ {a_c, b_c}` for all `c ∈ {1,2,3}`,
     or an edge leaving `U₁ × U₂ × U₃`) intersects every edge of `H`.

Define the three leakage slices `L_c = {e ∈ H : e_c ∉ U_c}` for `c ∈ {1, 2, 3}`.
We prove:
  - **Part (b) (`one_pair_local_general`):** Always, `τ(L₁) + τ(L₂) + τ(L₃) ≤ 4`.
  - **Part (a) (`one_pair_local_tau3`):** If `τ(H) ≥ 3`, then `τ(L₁) + τ(L₂) + τ(L₃) ≤ 1`.
  - **Also:** Always `τ(H) ≤ 3` (covered by `{a₁, a₂, a₃}`).
-/

namespace Ryser4

section OnePairLocal

variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- An edge `e` is a double-hit edge on `(A, B)` if all three coordinates lie in `{a_c, b_c}`. -/
def IsDoubleHit (a1 b1 : α) (a2 b2 : β) (a3 b3 : γ) (e : Edge4 α β γ δ) : Prop :=
  (e.v1 = a1 ∨ e.v1 = b1) ∧ (e.v2 = a2 ∨ e.v2 = b2) ∧ (e.v3 = a3 ∨ e.v3 = b3)

/-- Core-intersection hypothesis for the One-Pair Local Lemma:
    every double-hit edge and every edge leaving `U₁ × U₂ × U₃` intersects every edge of `H`. -/
def CoreIntersect (a1 b1 : α) (a2 b2 : β) (a3 b3 : γ)
    (U1 : Finset α) (U2 : Finset β) (U3 : Finset γ) (H : HGraph4 α β γ δ) : Prop :=
  ∀ e ∈ H, (IsDoubleHit a1 b1 a2 b2 a3 b3 e ∨ e.v1 ∉ U1 ∨ e.v2 ∉ U2 ∨ e.v3 ∉ U3) →
    ∀ f ∈ H, Intersect4 e f

/-- Every hypergraph hitting `A = (a₁, a₂, a₃)` has `τ(H) ≤ 3`. -/
lemma tau4_le_three_of_hitsTriple {H : HGraph4 α β γ δ} {a1 : α} {a2 : β} {a3 : γ}
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e) : tau4 H ≤ 3 := by
  have hcov : (⟨{a1}, {a2}, {a3}, ∅⟩ : Cover4 α β γ δ).Covers H := by
    intro e he
    rcases hHit e he with h | h | h
    · exact Or.inl (Finset.mem_singleton.mpr h)
    · exact Or.inr (Or.inl (Finset.mem_singleton.mpr h))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr h)))
  exact le_trans (tau4_le_of_cover hcov) (by simp [Cover4.card])

/-- Helper: cyclic rotation of parts `(1, 2, 3) → (2, 3, 1)`. -/
private def rotE (e : Edge4 α β γ δ) : Edge4 β γ α δ := ⟨e.v2, e.v3, e.v1, e.v4⟩

private lemma tau4_rotE_eq (H : HGraph4 α β γ δ) : tau4 (H.image rotE) = tau4 H := by
  apply le_antisymm
  · obtain ⟨C, hC_cov, hC_card⟩ := exists_min_cover4 H
    let C' : Cover4 β γ α δ := ⟨C.c2, C.c3, C.c1, C.c4⟩
    have hcov : C'.Covers (H.image rotE) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      rcases hC_cov e' he' with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    have hcard : C'.card = C.card := by simp [C', Cover4.card]; omega
    exact le_trans (tau4_le_of_cover hcov) (by omega)
  · obtain ⟨C, hC_cov, hC_card⟩ := exists_min_cover4 (H.image rotE)
    let C' : Cover4 α β γ δ := ⟨C.c3, C.c1, C.c2, C.c4⟩
    have hcov : C'.Covers H := by
      intro e he
      rcases hC_cov (rotE e) (Finset.mem_image_of_mem rotE he) with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    have hcard : C'.card = C.card := by simp [C', Cover4.card]; omega
    exact le_trans (tau4_le_of_cover hcov) (by omega)

private lemma coreIntersect_rot {H : HGraph4 α β γ δ}
    {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    {U1 : Finset α} {U2 : Finset β} {U3 : Finset γ}
    (hCore : CoreIntersect a1 b1 a2 b2 a3 b3 U1 U2 U3 H) :
    CoreIntersect a2 b2 a3 b3 a1 b1 U2 U3 U1 (H.image rotE) := by
  intro e he hcond f hf
  rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
  rcases Finset.mem_image.mp hf with ⟨f', hf', rfl⟩
  have hcond' : IsDoubleHit a1 b1 a2 b2 a3 b3 e' ∨ e'.v1 ∉ U1 ∨ e'.v2 ∉ U2 ∨ e'.v3 ∉ U3 := by
    rcases hcond with ⟨h2, h3, h1⟩ | h2 | h3 | h1
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inl h1)
  rcases hCore e' he' hcond' f' hf' with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
/-- Basic pattern classification for `L1 = {e ∈ H : e.v1 ∉ U1}`:
    every edge in `L1` has `(a2, b3)` or `(b2, a3)` on parts 2, 3. -/
private lemma L1_pattern
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    {U1 : Finset α} (ha1U : a1 ∈ U1) (hb1U : b1 ∈ U1)
    (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e)
    {e : Edge4 α β γ δ} (he : e ∈ H) (he1 : e.v1 ∉ U1) :
    (e.v2 = a2 ∧ e.v3 = b3) ∨ (e.v2 = b2 ∧ e.v3 = a3) := by
  have hnea : e.v1 ≠ a1 := fun h => he1 (h ▸ ha1U)
  have hneb : e.v1 ≠ b1 := fun h => he1 (h ▸ hb1U)
  rcases (hHit e he).1 with h | h | h
  · exact (hnea h).elim
  · rcases (hHit e he).2 with hb | hb | hb
    · exact (hneb hb).elim
    · exact (h2 (h.symm.trans hb)).elim
    · exact Or.inl ⟨h, hb⟩
  · rcases (hHit e he).2 with hb | hb | hb
    · exact (hneb hb).elim
    · exact Or.inr ⟨hb, h⟩
    · exact (h3 (h.symm.trans hb)).elim

/-- Every leakage slice `L1` has `τ(L1) ≤ 2` (covered by `{a2, b2}`). -/
private lemma tau4_L1_le_two
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    {U1 : Finset α} (ha1U : a1 ∈ U1) (hb1U : b1 ∈ U1)
    (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e) :
    tau4 (H.filter (fun e => e.v1 ∉ U1)) ≤ 2 := by
  have hcov : (⟨∅, {a2, b2}, ∅, ∅⟩ : Cover4 α β γ δ).Covers (H.filter (fun e => e.v1 ∉ U1)) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, he1⟩
    right; left
    rcases L1_pattern ha1U hb1U h2 h3 hHit heH he1 with ⟨hv2, _⟩ | ⟨hv2, _⟩
    · simp [hv2]
    · simp [hv2]
  exact le_trans (tau4_le_of_cover hcov)
    (by simp only [Cover4.card, Finset.card_empty, zero_add, add_zero]; exact Finset.card_le_two)

/-- If `τ(L1) ≥ 2`, there exist `ep, em ∈ L1` with opposite `(v2, v3)` signs, same `v1`, and `ep.v4 ≠ em.v4`. -/
private lemma L1_tau_ge_two_witnesses
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    {U1 : Finset α} {U2 : Finset β} {U3 : Finset γ}
    (ha1U : a1 ∈ U1) (hb1U : b1 ∈ U1)
    (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e)
    (hCore : CoreIntersect a1 b1 a2 b2 a3 b3 U1 U2 U3 H)
    (htau : 2 ≤ tau4 (H.filter (fun e => e.v1 ∉ U1))) :
    ∃ ep em, ep ∈ H ∧ ep.v1 ∉ U1 ∧ ep.v2 = a2 ∧ ep.v3 = b3 ∧
             em ∈ H ∧ em.v1 = ep.v1 ∧ em.v2 = b2 ∧ em.v3 = a3 ∧ ep.v4 ≠ em.v4 := by
  let L1 := H.filter (fun e => e.v1 ∉ U1)
  have hcov_a2 : ¬ (⟨∅, {a2}, ∅, ∅⟩ : Cover4 α β γ δ).Covers L1 := fun h => by
    have : tau4 L1 ≤ 1 := le_trans (tau4_le_of_cover h) (by simp [Cover4.card]); dsimp only [L1] at this; omega
  have hcov_b2 : ¬ (⟨∅, {b2}, ∅, ∅⟩ : Cover4 α β γ δ).Covers L1 := fun h => by
    have : tau4 L1 ≤ 1 := le_trans (tau4_le_of_cover h) (by simp [Cover4.card]); dsimp only [L1] at this; omega
  simp only [Cover4.Covers, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false,
    not_forall] at hcov_a2 hcov_b2
  rcases hcov_b2 with ⟨e0p, he0p, he0p_neb2⟩
  rcases hcov_a2 with ⟨e0m, he0m, he0m_nea2⟩
  have he0p_pat : e0p.v2 = a2 ∧ e0p.v3 = b3 := by
    rcases L1_pattern ha1U hb1U h2 h3 hHit (Finset.mem_filter.mp he0p).1 (Finset.mem_filter.mp he0p).2 with h | h
    · exact h
    · exact (he0p_neb2 h.1).elim
  have he0m_pat : e0m.v2 = b2 ∧ e0m.v3 = a3 := by
    rcases L1_pattern ha1U hb1U h2 h3 hHit (Finset.mem_filter.mp he0m).1 (Finset.mem_filter.mp he0m).2 with h | h
    · exact (he0m_nea2 h.1).elim
    · exact h
  -- Obtain pair (ep, em) with ep.v4 ≠ em.v4
  have hpair : ∃ ep em, ep ∈ L1 ∧ ep.v2 = a2 ∧ ep.v3 = b3 ∧
      em ∈ L1 ∧ em.v2 = b2 ∧ em.v3 = a3 ∧ ep.v4 ≠ em.v4 := by
    by_cases hv4 : e0p.v4 ≠ e0m.v4
    · exact ⟨e0p, e0m, he0p, he0p_pat.1, he0p_pat.2, he0m, he0m_pat.1, he0m_pat.2, hv4⟩
    · push Not at hv4
      have hcov_z : ¬ (⟨∅, ∅, ∅, {e0p.v4}⟩ : Cover4 α β γ δ).Covers L1 := fun h => by
        have : tau4 L1 ≤ 1 := le_trans (tau4_le_of_cover h) (by simp [Cover4.card]); dsimp only [L1] at this; omega
      simp only [Cover4.Covers, Finset.mem_singleton, Finset.notMem_empty, false_or, not_forall] at hcov_z
      rcases hcov_z with ⟨e1, he1, he1_ne4⟩
      rcases L1_pattern ha1U hb1U h2 h3 hHit (Finset.mem_filter.mp he1).1 (Finset.mem_filter.mp he1).2 with h | h
      · exact ⟨e1, e0m, he1, h.1, h.2, he0m, he0m_pat.1, he0m_pat.2, fun eq => he1_ne4 (eq.trans hv4.symm)⟩
      · exact ⟨e0p, e1, he0p, he0p_pat.1, he0p_pat.2, he1, h.1, h.2, Ne.symm he1_ne4⟩
  rcases hpair with ⟨ep, em, hep, hep2, hep3, hem, hem2, hem3, hne4⟩
  have hepH := (Finset.mem_filter.mp hep).1
  have hep1 := (Finset.mem_filter.mp hep).2
  have hemH := (Finset.mem_filter.mp hem).1
  have hv1_eq : em.v1 = ep.v1 := by
    rcases hCore ep hepH (Or.inr (Or.inl hep1)) em hemH with h | h | h | h
    · exact h.symm
    · exact (h2 (hep2.symm.trans (h.trans hem2))).elim
    · exact (h3 (hem3.symm.trans (h.symm.trans hep3))).elim
    · exact (hne4 h).elim
  exact ⟨ep, em, hepH, hep1, hep2, hep3, hemH, hv1_eq, hem2, hem3, hne4⟩

/-- **Part (b) helper:** If `τ(L1) ≥ 2`, then `τ(L2) ≤ 1`. -/
private lemma tau4_L2_le_one_of_tau4_L1_ge_two
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    {U1 : Finset α} {U2 : Finset β} {U3 : Finset γ}
    (ha1U : a1 ∈ U1) (hb1U : b1 ∈ U1) (ha2U : a2 ∈ U2) (hb2U : b2 ∈ U2)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e)
    (hCore : CoreIntersect a1 b1 a2 b2 a3 b3 U1 U2 U3 H)
    (htau1 : 2 ≤ tau4 (H.filter (fun e => e.v1 ∉ U1))) :
    tau4 (H.filter (fun e => e.v2 ∉ U2)) ≤ 1 := by
  let L1 := H.filter (fun e => e.v1 ∉ U1)
  let L2 := H.filter (fun e => e.v2 ∉ U2)
  obtain ⟨ep, em, hepH, hep1, hep2, hep3, hemH, hem1, hem2, hem3, hne4⟩ :=
    L1_tau_ge_two_witnesses ha1U hb1U h2 h3 hHit hCore htau1
  -- Since {ep.v1} does not cover L1, there is e' ∈ L1 with e'.v1 ≠ ep.v1
  have hcov_x1 : ¬ (⟨{ep.v1}, ∅, ∅, ∅⟩ : Cover4 α β γ δ).Covers L1 := fun h => by
    have : tau4 L1 ≤ 1 := le_trans (tau4_le_of_cover h) (by simp [Cover4.card]); dsimp only [L1] at this; omega
  simp only [Cover4.Covers, Finset.mem_singleton, Finset.notMem_empty, or_false, not_forall] at hcov_x1
  rcases hcov_x1 with ⟨e', he', he'_ne1⟩
  have he'H := (Finset.mem_filter.mp he').1
  have he'1 := (Finset.mem_filter.mp he').2
  -- Pattern of L2: every f ∈ L2 has (a1, b3) or (b1, a3)
  have hL2_pat : ∀ f ∈ L2, (f.v1 = a1 ∧ f.v3 = b3) ∨ (f.v1 = b1 ∧ f.v3 = a3) := by
    intro f hf
    have hfH := (Finset.mem_filter.mp hf).1
    have hf2 := (Finset.mem_filter.mp hf).2
    have hnea : f.v2 ≠ a2 := fun h => hf2 (h ▸ ha2U)
    have hneb : f.v2 ≠ b2 := fun h => hf2 (h ▸ hb2U)
    rcases (hHit f hfH).1 with h | h | h
    · rcases (hHit f hfH).2 with hb | hb | hb
      · exact (h1 (h.symm.trans hb)).elim
      · exact (hneb hb).elim
      · exact Or.inl ⟨h, hb⟩
    · exact (hnea h).elim
    · rcases (hHit f hfH).2 with hb | hb | hb
      · exact Or.inr ⟨hb, h⟩
      · exact (hneb hb).elim
      · exact (h3 (h.symm.trans hb)).elim
  rcases L1_pattern ha1U hb1U h2 h3 hHit he'H he'1 with ⟨he'2, he'3⟩ | ⟨he'2, he'3⟩
  · -- e' ∈ L1+: intersects em => e'.v4 = em.v4!
    have he'4 : e'.v4 = em.v4 := by
      rcases hCore e' he'H (Or.inr (Or.inl he'1)) em hemH with h | h | h | h
      · exact (he'_ne1 (h.trans hem1)).elim
      · exact (h2 (he'2.symm.trans (h.trans hem2))).elim
      · exact (h3 (hem3.symm.trans (h.symm.trans he'3))).elim
      · exact h
    -- No f ∈ L2 can have (b1, a3): would need f.v4 = ep.v4 (from ep) AND f.v4 = em.v4 (from e')!
    have hcov : (⟨{a1}, ∅, ∅, ∅⟩ : Cover4 α β γ δ).Covers L2 := by
      intro f hf
      rcases hL2_pat f hf with ⟨hf1, _⟩ | ⟨hf1, hf3⟩
      · exact Or.inl (Finset.mem_singleton.mpr hf1)
      · have hfH := (Finset.mem_filter.mp hf).1
        have hf2 := (Finset.mem_filter.mp hf).2
        have hfp : f.v4 = ep.v4 := by
          rcases hCore ep hepH (Or.inr (Or.inl hep1)) f hfH with h | h | h | h
          · exact (hep1 (h.trans hf1 ▸ hb1U)).elim
          · exact (hf2 (h.symm.trans hep2 ▸ ha2U)).elim
          · exact (h3 (hf3.symm.trans (h.symm.trans hep3))).elim
          · exact h.symm
        have hfe' : f.v4 = em.v4 := by
          rcases hCore e' he'H (Or.inr (Or.inl he'1)) f hfH with h | h | h | h
          · exact (he'1 (h.trans hf1 ▸ hb1U)).elim
          · exact (hf2 (h.symm.trans he'2 ▸ ha2U)).elim
          · exact (h3 (hf3.symm.trans (h.symm.trans he'3))).elim
          · exact h.symm.trans he'4
        exact (hne4 (hfp.symm.trans hfe')).elim
    exact le_trans (tau4_le_of_cover hcov) (by simp [Cover4.card])
  · -- e' ∈ L1-: intersects ep => e'.v4 = ep.v4!
    have he'4 : e'.v4 = ep.v4 := by
      rcases hCore e' he'H (Or.inr (Or.inl he'1)) ep hepH with h | h | h | h
      · exact (he'_ne1 h).elim
      · exact (h2 (hep2.symm.trans (h.symm.trans he'2))).elim
      · exact (h3 (he'3.symm.trans (h.trans hep3))).elim
      · exact h
    -- No f ∈ L2 can have (a1, b3): would need f.v4 = em.v4 (from em) AND f.v4 = ep.v4 (from e')!
    have hcov : (⟨{b1}, ∅, ∅, ∅⟩ : Cover4 α β γ δ).Covers L2 := by
      intro f hf
      rcases hL2_pat f hf with ⟨hf1, hf3⟩ | ⟨hf1, _⟩
      · have hfH := (Finset.mem_filter.mp hf).1
        have hf2 := (Finset.mem_filter.mp hf).2
        have hfm : f.v4 = em.v4 := by
          rcases hCore em hemH (Or.inr (Or.inl (hem1.symm ▸ hep1))) f hfH with h | h | h | h
          · exact (hep1 (hem1.symm ▸ (h.trans hf1 ▸ ha1U))).elim
          · exact (hf2 (h.symm.trans hem2 ▸ hb2U)).elim
          · exact (h3 (hem3.symm.trans (h.trans hf3))).elim
          · exact h.symm
        have hfe' : f.v4 = ep.v4 := by
          rcases hCore e' he'H (Or.inr (Or.inl he'1)) f hfH with h | h | h | h
          · exact (he'1 (h.trans hf1 ▸ ha1U)).elim
          · exact (hf2 (h.symm.trans he'2 ▸ hb2U)).elim
          · exact (h3 (he'3.symm.trans (h.trans hf3))).elim
          · exact h.symm.trans he'4
        exact (hne4 (hfe'.symm.trans hfm)).elim
      · exact Or.inl (Finset.mem_singleton.mpr hf1)
    exact le_trans (tau4_le_of_cover hcov) (by simp [Cover4.card])

/-- **Lemma 4(b) (General Leakage Bound):**
    Always, `τ(L₁) + τ(L₂) + τ(L₃) ≤ 4`. -/
theorem one_pair_local_general
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    {U1 : Finset α} {U2 : Finset β} {U3 : Finset γ}
    (ha1U : a1 ∈ U1) (hb1U : b1 ∈ U1)
    (ha2U : a2 ∈ U2) (hb2U : b2 ∈ U2)
    (ha3U : a3 ∈ U3) (hb3U : b3 ∈ U3)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e)
    (hCore : CoreIntersect a1 b1 a2 b2 a3 b3 U1 U2 U3 H) :
    tau4 (H.filter (fun e => e.v1 ∉ U1)) +
    tau4 (H.filter (fun e => e.v2 ∉ U2)) +
    tau4 (H.filter (fun e => e.v3 ∉ U3)) ≤ 4 := by
  have ht1 : tau4 (H.filter (fun e => e.v1 ∉ U1)) ≤ 2 :=
    tau4_L1_le_two ha1U hb1U h2 h3 hHit
  -- Use rotE to get ht2, ht3 and pairwise (≥ 2 → ≤ 1) implications!
  let H1 := H.image rotE
  have hHit1 : ∀ e ∈ H1, HitsTriple a2 a3 a1 e ∧ HitsTriple b2 b3 b1 e := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    constructor
    · rcases (hHit e' he').1 with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (hHit e' he').2 with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hCore1 : CoreIntersect a2 b2 a3 b3 a1 b1 U2 U3 U1 H1 := coreIntersect_rot hCore
  have hL2_eq : tau4 (H1.filter (fun e => e.v1 ∉ U2)) = tau4 (H.filter (fun e => e.v2 ∉ U2)) := by
    have hfeq : H1.filter (fun e => e.v1 ∉ U2) = (H.filter (fun e => e.v2 ∉ U2)).image rotE := by
      ext e
      simp only [H1, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e', he', rfl⟩, h2'⟩; exact ⟨e', ⟨he', h2'⟩, rfl⟩
      · rintro ⟨e', ⟨he', h2'⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, h2'⟩
    rw [hfeq, tau4_rotE_eq]
  have hL3_eq : tau4 (H1.filter (fun e => e.v2 ∉ U3)) = tau4 (H.filter (fun e => e.v3 ∉ U3)) := by
    have hfeq : H1.filter (fun e => e.v2 ∉ U3) = (H.filter (fun e => e.v3 ∉ U3)).image rotE := by
      ext e
      simp only [H1, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e', he', rfl⟩, h3'⟩; exact ⟨e', ⟨he', h3'⟩, rfl⟩
      · rintro ⟨e', ⟨he', h3'⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, h3'⟩
    rw [hfeq, tau4_rotE_eq]
  let H2 := H1.image rotE
  have hHit2 : ∀ e ∈ H2, HitsTriple a3 a1 a2 e ∧ HitsTriple b3 b1 b2 e := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    constructor
    · rcases (hHit1 e' he').1 with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (hHit1 e' he').2 with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hCore2 : CoreIntersect a3 b3 a1 b1 a2 b2 U3 U1 U2 H2 := coreIntersect_rot hCore1
  have hL3_eq2 : tau4 (H2.filter (fun e => e.v1 ∉ U3)) = tau4 (H.filter (fun e => e.v3 ∉ U3)) := by
    have hfeq : H2.filter (fun e => e.v1 ∉ U3) = (H1.filter (fun e => e.v2 ∉ U3)).image rotE := by
      ext e
      simp only [H2, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e', he', rfl⟩, h3'⟩; exact ⟨e', ⟨he', h3'⟩, rfl⟩
      · rintro ⟨e', ⟨he', h3'⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, h3'⟩
    rw [hfeq, tau4_rotE_eq, hL3_eq]
  have hL1_eq2 : tau4 (H2.filter (fun e => e.v2 ∉ U1)) = tau4 (H.filter (fun e => e.v1 ∉ U1)) := by
    have hfeq : H2.filter (fun e => e.v2 ∉ U1) = (H1.filter (fun e => e.v3 ∉ U1)).image rotE := by
      ext e
      simp only [H2, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e', he', rfl⟩, h1'⟩; exact ⟨e', ⟨he', h1'⟩, rfl⟩
      · rintro ⟨e', ⟨he', h1'⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, h1'⟩
    have hfeq1 : H1.filter (fun e => e.v3 ∉ U1) = (H.filter (fun e => e.v1 ∉ U1)).image rotE := by
      ext e
      simp only [H1, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e', he', rfl⟩, h1'⟩; exact ⟨e', ⟨he', h1'⟩, rfl⟩
      · rintro ⟨e', ⟨he', h1'⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, h1'⟩
    rw [hfeq, tau4_rotE_eq, hfeq1, tau4_rotE_eq]
  have ht2 : tau4 (H.filter (fun e => e.v2 ∉ U2)) ≤ 2 := by
    rw [← hL2_eq]; exact tau4_L1_le_two ha2U hb2U h3 h1 hHit1
  have ht3 : tau4 (H.filter (fun e => e.v3 ∉ U3)) ≤ 2 := by
    rw [← hL3_eq2]; exact tau4_L1_le_two ha3U hb3U h1 h2 hHit2
  by_cases h12 : 2 ≤ tau4 (H.filter (fun e => e.v1 ∉ U1))
  · have h2_le := tau4_L2_le_one_of_tau4_L1_ge_two ha1U hb1U ha2U hb2U h1 h2 h3 hHit hCore h12
    -- Also tau(L3) ≤ 1: if tau(L3) ≥ 2, then by rotation tau(L1) ≤ 1, contradicting h12!
    by_cases h32 : 2 ≤ tau4 (H.filter (fun e => e.v3 ∉ U3))
    · rw [← hL3_eq2] at h32
      have h1_le := tau4_L2_le_one_of_tau4_L1_ge_two ha3U hb3U ha1U hb1U h3 h1 h2 hHit2 hCore2 h32
      rw [hL1_eq2] at h1_le
      omega
    · omega
  · by_cases h22 : 2 ≤ tau4 (H.filter (fun e => e.v2 ∉ U2))
    · rw [← hL2_eq] at h22
      have h3_le := tau4_L2_le_one_of_tau4_L1_ge_two ha2U hb2U ha3U hb3U h2 h3 h1 hHit1 hCore1 h22
      rw [hL3_eq] at h3_le
      omega
    · omega

/-- **Lemma 4(a) Step 1:** If `τ(H) ≥ 3`, then `τ(L1) ≤ 1`. -/
private lemma step1_tau_L1_le_one
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    {U1 : Finset α} {U2 : Finset β} {U3 : Finset γ}
    (ha1U : a1 ∈ U1) (hb1U : b1 ∈ U1)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e)
    (hCore : CoreIntersect a1 b1 a2 b2 a3 b3 U1 U2 U3 H)
    (htauH : 3 ≤ tau4 H) :
    tau4 (H.filter (fun e => e.v1 ∉ U1)) ≤ 1 := by
  by_contra hge
  push Not at hge
  obtain ⟨ep, em, hepH, hep1, hep2, hep3, hemH, hem1, hem2, hem3, hne4⟩ :=
    L1_tau_ge_two_witnesses ha1U hb1U h2 h3 hHit hCore hge
  let x1 := ep.v1
  let z4 := ep.v4
  let w4 := em.v4
  -- Helper: any edge h ∈ H with h.v1 ∈ U1 and ¬IsDoubleHit must have h.v4 ∈ {z4, w4}!
  have hnon0_v4 : ∀ h ∈ H, h.v1 ∈ U1 → ¬ IsDoubleHit a1 b1 a2 b2 a3 b3 h →
      h.v4 = z4 ∨ h.v4 = w4 := by
    intro h hh h1U hnotD
    by_contra hne
    push Not at hne
    have hx1ne : h.v1 ≠ x1 := fun eq => hep1 (by dsimp only [x1] at eq; rw [← eq]; exact h1U)
    have hp : h.v2 = a2 ∨ h.v3 = b3 := by
      rcases hCore ep hepH (Or.inr (Or.inl hep1)) h hh with eq | eq | eq | eq
      · exact (hx1ne eq.symm).elim
      · exact Or.inl (eq.symm.trans hep2)
      · exact Or.inr (eq.symm.trans hep3)
      · exact (hne.1 eq.symm).elim
    have hm : h.v2 = b2 ∨ h.v3 = a3 := by
      rcases hCore em hemH (Or.inr (Or.inl (hem1.symm ▸ hep1))) h hh with eq | eq | eq | eq
      · exact (hx1ne (eq.symm.trans hem1)).elim
      · exact Or.inl (eq.symm.trans hem2)
      · exact Or.inr (eq.symm.trans hem3)
      · exact (hne.2 eq.symm).elim
    rcases hp with h2a | h3b <;> rcases hm with h2b | h3a
    · exact h2 (h2a.symm.trans h2b)
    · -- h.v2 = a2, h.v3 = a3; hits B => h.v1 = b1 => IsDoubleHit!
      have h1b : h.v1 = b1 := by
        rcases (hHit h hh).2 with hb | hb | hb
        · exact hb
        · exact (h2 (h2a.symm.trans hb)).elim
        · exact (h3 (h3a.symm.trans hb)).elim
      exact hnotD ⟨Or.inr h1b, Or.inl h2a, Or.inl h3a⟩
    · -- h.v2 = b2, h.v3 = b3; hits A => h.v1 = a1 => IsDoubleHit!
      have h1a : h.v1 = a1 := by
        rcases (hHit h hh).1 with ha | ha | ha
        · exact ha
        · exact (h2 (ha.symm.trans h2b)).elim
        · exact (h3 (ha.symm.trans h3b)).elim
      exact hnotD ⟨Or.inl h1a, Or.inr h2b, Or.inr h3b⟩
    · exact h3 (h3a.symm.trans h3b)
  -- Since {z4, w4} does not cover H, pick hstar ∈ H with hstar.v4 ∉ {z4, w4}
  have hcov_zw : ¬ (⟨∅, ∅, ∅, {z4, w4}⟩ : Cover4 α β γ δ).Covers H := fun hc => by
    have := le_trans (tau4_le_of_cover hc)
      (by simp only [Cover4.card, Finset.card_empty, zero_add]; exact Finset.card_le_two)
    omega
  simp only [Cover4.Covers, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    false_or, not_forall, not_or] at hcov_zw
  rcases hcov_zw with ⟨hstar, hhstar, hu_nez, hu_new⟩
  let u4 := hstar.v4
  by_cases hx : hstar.v1 = x1
  · -- Case 1A: hstar.v1 = x1 => hstar ∈ L1+ ∪ L1- => all non-core edges share one v4 => H is intersecting!
    have hhstar_notU1 : hstar.v1 ∉ U1 := hx.symm ▸ hep1
    rcases L1_pattern ha1U hb1U h2 h3 hHit hhstar hhstar_notU1 with ⟨hs2, hs3⟩ | ⟨hs2, hs3⟩
    · -- hstar ∈ L1+: every non-core h ∈ H has h.v4 = w4!
      have hall_w4 : ∀ h ∈ H, h.v1 ∈ U1 → ¬ IsDoubleHit a1 b1 a2 b2 a3 b3 h → h.v4 = w4 := by
        intro h hh h1U hnotD
        rcases hnon0_v4 h hh h1U hnotD with hz | hw
        · -- h.v4 = z4 (≠ u4, ≠ w4): intersects hstar and em => double-hit, contradiction!
          exfalso
          have hx1ne : h.v1 ≠ x1 := fun eq => hep1 (by dsimp only [x1] at eq; rw [← eq]; exact h1U)
          have hhs : h.v2 = a2 ∨ h.v3 = b3 := by
            rcases hCore hstar hhstar (Or.inr (Or.inl hhstar_notU1)) h hh with eq | eq | eq | eq
            · exact (hx1ne (eq.symm.trans hx)).elim
            · exact Or.inl (eq.symm.trans hs2)
            · exact Or.inr (eq.symm.trans hs3)
            · exact (hu_nez (eq.trans hz)).elim
          have hhm : h.v2 = b2 ∨ h.v3 = a3 := by
            rcases hCore em hemH (Or.inr (Or.inl (hem1.symm ▸ hep1))) h hh with eq | eq | eq | eq
            · exact (hx1ne (eq.symm.trans hem1)).elim
            · exact Or.inl (eq.symm.trans hem2)
            · exact Or.inr (eq.symm.trans hem3)
            · exact (hne4 (hz.symm.trans eq.symm)).elim
          rcases hhs with h2a | h3b <;> rcases hhm with h2b | h3a
          · exact h2 (h2a.symm.trans h2b)
          · have h1b : h.v1 = b1 := by
              rcases (hHit h hh).2 with hb | hb | hb
              · exact hb
              · exact (h2 (h2a.symm.trans hb)).elim
              · exact (h3 (h3a.symm.trans hb)).elim
            exact hnotD ⟨Or.inr h1b, Or.inl h2a, Or.inl h3a⟩
          · have h1a : h.v1 = a1 := by
              rcases (hHit h hh).1 with ha | ha | ha
              · exact ha
              · exact (h2 (ha.symm.trans h2b)).elim
              · exact (h3 (ha.symm.trans h3b)).elim
            exact hnotD ⟨Or.inl h1a, Or.inr h2b, Or.inr h3b⟩
          · exact h3 (h3a.symm.trans h3b)
        · exact hw
      have hIntH : IsIntersecting4 H := by
        intro e he f hf
        by_cases heC : IsDoubleHit a1 b1 a2 b2 a3 b3 e ∨ e.v1 ∉ U1 ∨ e.v2 ∉ U2 ∨ e.v3 ∉ U3
        · exact hCore e he heC f hf
        · by_cases hfC : IsDoubleHit a1 b1 a2 b2 a3 b3 f ∨ f.v1 ∉ U1 ∨ f.v2 ∉ U2 ∨ f.v3 ∉ U3
          · exact intersect4_symm (hCore f hf hfC e he)
          · push Not at heC hfC
            exact Or.inr (Or.inr (Or.inr ((hall_w4 e he heC.2.1 heC.1).trans (hall_w4 f hf hfC.2.1 hfC.1).symm)))
      have := two_disjoint_triples h1 h2 h3 hIntH hHit
      omega
    · -- hstar ∈ L1-: every non-core h ∈ H has h.v4 = z4!
      have hall_z4 : ∀ h ∈ H, h.v1 ∈ U1 → ¬ IsDoubleHit a1 b1 a2 b2 a3 b3 h → h.v4 = z4 := by
        intro h hh h1U hnotD
        rcases hnon0_v4 h hh h1U hnotD with hz | hw
        · exact hz
        · exfalso
          have hx1ne : h.v1 ≠ x1 := fun eq => hep1 (by dsimp only [x1] at eq; rw [← eq]; exact h1U)
          have hhp : h.v2 = a2 ∨ h.v3 = b3 := by
            rcases hCore ep hepH (Or.inr (Or.inl hep1)) h hh with eq | eq | eq | eq
            · exact (hx1ne eq.symm).elim
            · exact Or.inl (eq.symm.trans hep2)
            · exact Or.inr (eq.symm.trans hep3)
            · exact (hne4 (eq.trans hw)).elim
          have hhs : h.v2 = b2 ∨ h.v3 = a3 := by
            rcases hCore hstar hhstar (Or.inr (Or.inl hhstar_notU1)) h hh with eq | eq | eq | eq
            · exact (hx1ne (eq.symm.trans hx)).elim
            · exact Or.inl (eq.symm.trans hs2)
            · exact Or.inr (eq.symm.trans hs3)
            · exact (hu_new (eq.trans hw)).elim
          rcases hhp with h2a | h3b <;> rcases hhs with h2b | h3a
          · exact h2 (h2a.symm.trans h2b)
          · have h1b : h.v1 = b1 := by
              rcases (hHit h hh).2 with hb | hb | hb
              · exact hb
              · exact (h2 (h2a.symm.trans hb)).elim
              · exact (h3 (h3a.symm.trans hb)).elim
            exact hnotD ⟨Or.inr h1b, Or.inl h2a, Or.inl h3a⟩
          · have h1a : h.v1 = a1 := by
              rcases (hHit h hh).1 with ha | ha | ha
              · exact ha
              · exact (h2 (ha.symm.trans h2b)).elim
              · exact (h3 (ha.symm.trans h3b)).elim
            exact hnotD ⟨Or.inl h1a, Or.inr h2b, Or.inr h3b⟩
          · exact h3 (h3a.symm.trans h3b)
      have hIntH : IsIntersecting4 H := by
        intro e he f hf
        by_cases heC : IsDoubleHit a1 b1 a2 b2 a3 b3 e ∨ e.v1 ∉ U1 ∨ e.v2 ∉ U2 ∨ e.v3 ∉ U3
        · exact hCore e he heC f hf
        · by_cases hfC : IsDoubleHit a1 b1 a2 b2 a3 b3 f ∨ f.v1 ∉ U1 ∨ f.v2 ∉ U2 ∨ f.v3 ∉ U3
          · exact intersect4_symm (hCore f hf hfC e he)
          · push Not at heC hfC
            exact Or.inr (Or.inr (Or.inr ((hall_z4 e he heC.2.1 heC.1).trans (hall_z4 f hf hfC.2.1 hfC.1).symm)))
      have := two_disjoint_triples h1 h2 h3 hIntH hHit
      omega
  · -- Case 1B: hstar.v1 ≠ x1 => hstar ∈ D_* is either (b1, a2, a3, u4) or (a1, b2, b3, u4)
    have hsp : hstar.v2 = a2 ∨ hstar.v3 = b3 := by
      rcases hCore ep hepH (Or.inr (Or.inl hep1)) hstar hhstar with eq | eq | eq | eq
      · exact (hx eq.symm).elim
      · exact Or.inl (eq.symm.trans hep2)
      · exact Or.inr (eq.symm.trans hep3)
      · exact (hu_nez eq.symm).elim
    have hsm : hstar.v2 = b2 ∨ hstar.v3 = a3 := by
      rcases hCore em hemH (Or.inr (Or.inl (hem1.symm ▸ hep1))) hstar hhstar with eq | eq | eq | eq
      · exact (hx (eq.symm.trans hem1)).elim
      · exact Or.inl (eq.symm.trans hem2)
      · exact Or.inr (eq.symm.trans hem3)
      · exact (hu_new eq.symm).elim
    -- Both subcases (b1, a2, a3, u4) and (a1, b2, b3, u4) give a contradiction via {a2, b2}!
    have hboth : (hstar.v1 = b1 ∧ hstar.v2 = a2 ∧ hstar.v3 = a3) ∨
                 (hstar.v1 = a1 ∧ hstar.v2 = b2 ∧ hstar.v3 = b3) := by
      rcases hsp with h2a | h3b <;> rcases hsm with h2b | h3a
      · exact (h2 (h2a.symm.trans h2b)).elim
      · have h1b : hstar.v1 = b1 := by
          rcases (hHit hstar hhstar).2 with hb | hb | hb
          · exact hb
          · exact (h2 (h2a.symm.trans hb)).elim
          · exact (h3 (h3a.symm.trans hb)).elim
        exact Or.inl ⟨h1b, h2a, h3a⟩
      · have h1a : hstar.v1 = a1 := by
          rcases (hHit hstar hhstar).1 with ha | ha | ha
          · exact ha
          · exact (h2 (ha.symm.trans h2b)).elim
          · exact (h3 (ha.symm.trans h3b)).elim
        exact Or.inr ⟨h1a, h2b, h3b⟩
      · exact (h3 (h3a.symm.trans h3b)).elim
    rcases hboth with ⟨hs1, hs2, hs3⟩ | ⟨hs1, hs2, hs3⟩
    · -- hstar = (b1, a2, a3, u4) ∈ D_*!
      have hsD : IsDoubleHit a1 b1 a2 b2 a3 b3 hstar := ⟨Or.inr hs1, Or.inl hs2, Or.inl hs3⟩
      -- {a2, a3} fails to cover H => pick q ∈ H missing {a2, a3}
      have hcov_a23 : ¬ (⟨∅, {a2}, {a3}, ∅⟩ : Cover4 α β γ δ).Covers H := fun hc => by
        have : tau4 H ≤ 2 := le_trans (tau4_le_of_cover hc) (by simp [Cover4.card]); omega
      simp only [Cover4.Covers, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false,
        not_forall, not_or] at hcov_a23
      rcases hcov_a23 with ⟨q, hq, hq2a, hq3a⟩
      -- q hits A at a1!
      have hq1a : q.v1 = a1 := by
        rcases (hHit q hq).1 with h | h | h
        · exact h
        · exact (hq2a h).elim
        · exact (hq3a h).elim
      -- q intersects hstar = (b1, a2, a3, u4) => q.v4 = u4!
      have hq4 : q.v4 = u4 := by
        rcases hCore hstar hhstar (Or.inl hsD) q hq with eq | eq | eq | eq
        · exact (h1 (hq1a.symm.trans (eq.symm.trans hs1))).elim
        · exact (hq2a (eq.symm.trans hs2)).elim
        · exact (hq3a (eq.symm.trans hs3)).elim
        · exact eq.symm
      -- q intersects ep and em (with q.v4 = u4 ∉ {z4, w4}, q.v1 = a1 ≠ x1) => q = (a1, b2, b3, u4)!
      have hq3b : q.v3 = b3 := by
        rcases hCore ep hepH (Or.inr (Or.inl hep1)) q hq with eq | eq | eq | eq
        · exact (hep1 (eq.trans hq1a ▸ ha1U)).elim
        · exact (hq2a (eq.symm.trans hep2)).elim
        · exact eq.symm.trans hep3
        · exact (hu_nez (hq4.symm.trans eq.symm)).elim
      have hq2b : q.v2 = b2 := by
        rcases hCore em hemH (Or.inr (Or.inl (hem1.symm ▸ hep1))) q hq with eq | eq | eq | eq
        · exact (hep1 (hem1.symm ▸ (eq.trans hq1a ▸ ha1U))).elim
        · exact eq.symm.trans hem2
        · exact (hq3a (eq.symm.trans hem3)).elim
        · exact (hu_new (hq4.symm.trans eq.symm)).elim
      have hqD : IsDoubleHit a1 b1 a2 b2 a3 b3 q := ⟨Or.inl hq1a, Or.inr hq2b, Or.inr hq3b⟩
      -- Now {a2, b2} covers ALL of H!
      have hcov_ab2 : (⟨∅, {a2, b2}, ∅, ∅⟩ : Cover4 α β γ δ).Covers H := by
        intro r hr
        by_cases hr2a : r.v2 = a2
        · exact Or.inr (Or.inl (by simp [hr2a]))
        by_cases hr2b : r.v2 = b2
        · exact Or.inr (Or.inl (by simp [hr2b]))
        exfalso
        -- r hits A and B on parts 1, 3: either (a1, b3) or (b1, a3)
        rcases (hHit r hr).1 with hr1a | hr2 | hr3a
        · have hr3b : r.v3 = b3 := by
            rcases (hHit r hr).2 with h | h | h
            · exact (h1 (hr1a.symm.trans h)).elim
            · exact (hr2b h).elim
            · exact h
          -- r misses em on 1,2,3 => r.v4 = w4; misses hstar on 1,2,3 => r.v4 = u4!
          have hrw : r.v4 = w4 := by
            rcases hCore em hemH (Or.inr (Or.inl (hem1.symm ▸ hep1))) r hr with eq | eq | eq | eq
            · exact (hep1 (hem1.symm ▸ (eq.trans hr1a ▸ ha1U))).elim
            · exact (hr2b (eq.symm.trans hem2)).elim
            · exact (h3 (hem3.symm.trans (eq.trans hr3b))).elim
            · exact eq.symm
          have hru : r.v4 = u4 := by
            rcases hCore hstar hhstar (Or.inl hsD) r hr with eq | eq | eq | eq
            · exact (h1 (hr1a.symm.trans (eq.symm.trans hs1))).elim
            · exact (hr2a (eq.symm.trans hs2)).elim
            · exact (h3 (hs3.symm.trans (eq.trans hr3b))).elim
            · exact eq.symm
          exact hu_new (hru.symm.trans hrw)
        · exact hr2a hr2
        · have hr1b : r.v1 = b1 := by
            rcases (hHit r hr).2 with h | h | h
            · exact h
            · exact (hr2b h).elim
            · exact (h3 (hr3a.symm.trans h)).elim
          -- r misses ep on 1,2,3 => r.v4 = z4; misses q on 1,2,3 => r.v4 = u4!
          have hrz : r.v4 = z4 := by
            rcases hCore ep hepH (Or.inr (Or.inl hep1)) r hr with eq | eq | eq | eq
            · exact (hep1 (eq.trans hr1b ▸ hb1U)).elim
            · exact (hr2a (eq.symm.trans hep2)).elim
            · exact (h3 (hr3a.symm.trans (eq.symm.trans hep3))).elim
            · exact eq.symm
          have hru : r.v4 = u4 := by
            rcases hCore q hq (Or.inl hqD) r hr with eq | eq | eq | eq
            · exact (h1 (hq1a.symm.trans (eq.trans hr1b))).elim
            · exact (hr2b (eq.symm.trans hq2b)).elim
            · exact (h3 (hr3a.symm.trans (eq.symm.trans hq3b))).elim
            · exact eq.symm.trans hq4
          exact hu_nez (hru.symm.trans hrz)
      have := le_trans (tau4_le_of_cover hcov_ab2)
        (by simp only [Cover4.card, Finset.card_empty, zero_add, add_zero]; exact Finset.card_le_two)
      omega
    · -- Symmetric case: hstar = (a1, b2, b3, u4) ∈ D_*!
      have hsD : IsDoubleHit a1 b1 a2 b2 a3 b3 hstar := ⟨Or.inl hs1, Or.inr hs2, Or.inr hs3⟩
      have hcov_b23 : ¬ (⟨∅, {b2}, {b3}, ∅⟩ : Cover4 α β γ δ).Covers H := fun hc => by
        have : tau4 H ≤ 2 := le_trans (tau4_le_of_cover hc) (by simp [Cover4.card]); omega
      simp only [Cover4.Covers, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false,
        not_forall, not_or] at hcov_b23
      rcases hcov_b23 with ⟨q, hq, hq2b, hq3b⟩
      have hq1b : q.v1 = b1 := by
        rcases (hHit q hq).2 with h | h | h
        · exact h
        · exact (hq2b h).elim
        · exact (hq3b h).elim
      have hq4 : q.v4 = u4 := by
        rcases hCore hstar hhstar (Or.inl hsD) q hq with eq | eq | eq | eq
        · exact (h1 (hs1.symm.trans (eq.trans hq1b))).elim
        · exact (hq2b (eq.symm.trans hs2)).elim
        · exact (hq3b (eq.symm.trans hs3)).elim
        · exact eq.symm
      have hq2a : q.v2 = a2 := by
        rcases hCore ep hepH (Or.inr (Or.inl hep1)) q hq with eq | eq | eq | eq
        · exact (hep1 (eq.trans hq1b ▸ hb1U)).elim
        · exact eq.symm.trans hep2
        · exact (hq3b (eq.symm.trans hep3)).elim
        · exact (hu_nez (hq4.symm.trans eq.symm)).elim
      have hq3a : q.v3 = a3 := by
        rcases hCore em hemH (Or.inr (Or.inl (hem1.symm ▸ hep1))) q hq with eq | eq | eq | eq
        · exact (hep1 (hem1.symm ▸ (eq.trans hq1b ▸ hb1U))).elim
        · exact (hq2b (eq.symm.trans hem2)).elim
        · exact eq.symm.trans hem3
        · exact (hu_new (hq4.symm.trans eq.symm)).elim
      have hqD : IsDoubleHit a1 b1 a2 b2 a3 b3 q := ⟨Or.inr hq1b, Or.inl hq2a, Or.inl hq3a⟩
      have hcov_ab2 : (⟨∅, {a2, b2}, ∅, ∅⟩ : Cover4 α β γ δ).Covers H := by
        intro r hr
        by_cases hr2a : r.v2 = a2
        · exact Or.inr (Or.inl (by simp [hr2a]))
        by_cases hr2b : r.v2 = b2
        · exact Or.inr (Or.inl (by simp [hr2b]))
        exfalso
        rcases (hHit r hr).1 with hr1a | hr2 | hr3a
        · have hr3b : r.v3 = b3 := by
            rcases (hHit r hr).2 with h | h | h
            · exact (h1 (hr1a.symm.trans h)).elim
            · exact (hr2b h).elim
            · exact h
          have hrw : r.v4 = w4 := by
            rcases hCore em hemH (Or.inr (Or.inl (hem1.symm ▸ hep1))) r hr with eq | eq | eq | eq
            · exact (hep1 (hem1.symm ▸ (eq.trans hr1a ▸ ha1U))).elim
            · exact (hr2b (eq.symm.trans hem2)).elim
            · exact (h3 (hem3.symm.trans (eq.trans hr3b))).elim
            · exact eq.symm
          have hru : r.v4 = u4 := by
            rcases hCore q hq (Or.inl hqD) r hr with eq | eq | eq | eq
            · exact (h1 (hr1a.symm.trans (eq.symm.trans hq1b))).elim
            · exact (hr2a (eq.symm.trans hq2a)).elim
            · exact (h3 (hq3a.symm.trans (eq.trans hr3b))).elim
            · exact eq.symm.trans hq4
          exact hu_new (hru.symm.trans hrw)
        · exact hr2a hr2
        · have hr1b : r.v1 = b1 := by
            rcases (hHit r hr).2 with h | h | h
            · exact h
            · exact (hr2b h).elim
            · exact (h3 (hr3a.symm.trans h)).elim
          have hrz : r.v4 = z4 := by
            rcases hCore ep hepH (Or.inr (Or.inl hep1)) r hr with eq | eq | eq | eq
            · exact (hep1 (eq.trans hr1b ▸ hb1U)).elim
            · exact (hr2a (eq.symm.trans hep2)).elim
            · exact (h3 (hr3a.symm.trans (eq.symm.trans hep3))).elim
            · exact eq.symm
          have hru : r.v4 = u4 := by
            rcases hCore hstar hhstar (Or.inl hsD) r hr with eq | eq | eq | eq
            · exact (h1 (hs1.symm.trans (eq.trans hr1b))).elim
            · exact (hr2b (eq.symm.trans hs2)).elim
            · exact (h3 (hr3a.symm.trans (eq.symm.trans hs3))).elim
            · exact eq.symm
          exact hu_nez (hru.symm.trans hrz)
      have := le_trans (tau4_le_of_cover hcov_ab2)
        (by simp only [Cover4.card, Finset.card_empty, zero_add, add_zero]; exact Finset.card_le_two)
      omega

/-- **Lemma 4(a) Step 2 (Subcase 2b):**
    Given `e1 = (x1, a2, b3, z4) ∈ L1` and `e2 = (a1, y2, b3, w4) ∈ L2`, `τ(H) ≥ 3` is impossible! -/
private lemma step2b_impossible
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    {U1 : Finset α} {U2 : Finset β} {U3 : Finset γ}
    (ha1U : a1 ∈ U1) (hb1U : b1 ∈ U1) (ha2U : a2 ∈ U2) (hb2U : b2 ∈ U2)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e)
    (hCore : CoreIntersect a1 b1 a2 b2 a3 b3 U1 U2 U3 H)
    (htauH : 3 ≤ tau4 H)
    {e1 e2 : Edge4 α β γ δ}
    (he1H : e1 ∈ H) (he1_1 : e1.v1 ∉ U1) (he1_2 : e1.v2 = a2) (he1_3 : e1.v3 = b3)
    (he2H : e2 ∈ H) (he2_1 : e2.v1 = a1) (he2_2 : e2.v2 ∉ U2) (he2_3 : e2.v3 = b3) :
    False := by
  let x1 := e1.v1
  let z4 := e1.v4
  let y2 := e2.v2
  let w4 := e2.v4
  have hx1a : x1 ≠ a1 := fun h => he1_1 (by dsimp only [x1] at h; rw [h]; exact ha1U)
  have hx1b : x1 ≠ b1 := fun h => he1_1 (by dsimp only [x1] at h; rw [h]; exact hb1U)
  have hy2a : y2 ≠ a2 := fun h => he2_2 (by dsimp only [y2] at h; rw [h]; exact ha2U)
  have hy2b : y2 ≠ b2 := fun h => he2_2 (by dsimp only [y2] at h; rw [h]; exact hb2U)
  -- Step 1: every h ∈ H with h.v3 ≠ b3 has h.v4 = z4 ∨ h.v4 = w4
  have hmiss_b3_v4 : ∀ h ∈ H, h.v3 ≠ b3 → h.v4 = z4 ∨ h.v4 = w4 := by
    intro h hh h3b
    by_contra hne
    push Not at hne
    have hi1 : h.v1 = x1 ∨ h.v2 = a2 := by
      rcases hCore e1 he1H (Or.inr (Or.inl he1_1)) h hh with eq | eq | eq | eq
      · exact Or.inl eq.symm
      · exact Or.inr (eq.symm.trans he1_2)
      · exact (h3b (eq.symm.trans he1_3)).elim
      · exact (hne.1 eq.symm).elim
    have hi2 : h.v1 = a1 ∨ h.v2 = y2 := by
      rcases hCore e2 he2H (Or.inr (Or.inr (Or.inl he2_2))) h hh with eq | eq | eq | eq
      · exact Or.inl (eq.symm.trans he2_1)
      · exact Or.inr eq.symm
      · exact (h3b (eq.symm.trans he2_3)).elim
      · exact (hne.2 eq.symm).elim
    rcases hi1 with hv1 | hv2 <;> rcases hi2 with hv1' | hv2'
    · exact hx1a (hv1.symm.trans hv1')
    · -- h.v1 = x1 (∉ {a1,b1}), h.v2 = y2 (∉ {a2,b2}), h.v3 ≠ b3 => misses B!
      rcases (hHit h hh).2 with hb | hb | hb
      · exact hx1b (hv1.symm.trans hb)
      · exact hy2b (hv2'.symm.trans hb)
      · exact h3b hb
    · -- h.v1 = a1, h.v2 = a2, h.v3 ≠ b3 => misses B!
      rcases (hHit h hh).2 with hb | hb | hb
      · exact h1 (hv1'.symm.trans hb)
      · exact h2 (hv2.symm.trans hb)
      · exact h3b hb
    · exact hy2a (hv2'.symm.trans hv2)
  -- Step 2: z4 ≠ w4 (else {b3, z4} covers H)
  have hzw : z4 ≠ w4 := by
    intro heq
    have hcov : (⟨∅, ∅, {b3}, {z4}⟩ : Cover4 α β γ δ).Covers H := by
      intro h hh
      by_cases h3b : h.v3 = b3
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr h3b)))
      · right; right; right
        rw [Finset.mem_singleton]
        rcases hmiss_b3_v4 h hh h3b with hz | hw
        · exact hz
        · exact hw.trans heq.symm
    have : tau4 H ≤ 2 := le_trans (tau4_le_of_cover hcov) (by simp [Cover4.card])
    omega
  -- Step 3: 4-way classification of every h ∈ H with h.v3 ≠ b3
  have hclass : ∀ h ∈ H, h.v3 ≠ b3 →
      (h.v4 = z4 ∧ h.v1 = a1 ∧ h.v2 = b2) ∨
      (h.v4 = z4 ∧ h.v1 = b1 ∧ h.v2 = y2 ∧ h.v3 = a3) ∨
      (h.v4 = w4 ∧ h.v1 = b1 ∧ h.v2 = a2) ∨
      (h.v4 = w4 ∧ h.v1 = x1 ∧ h.v2 = b2 ∧ h.v3 = a3) := by
    intro h hh h3b
    rcases hmiss_b3_v4 h hh h3b with hz | hw
    · -- h.v4 = z4 (≠ w4): hits e2 at a1 or y2
      have hi2 : h.v1 = a1 ∨ h.v2 = y2 := by
        rcases hCore e2 he2H (Or.inr (Or.inr (Or.inl he2_2))) h hh with eq | eq | eq | eq
        · exact Or.inl (eq.symm.trans he2_1)
        · exact Or.inr eq.symm
        · exact (h3b (eq.symm.trans he2_3)).elim
        · exact (hzw (hz.symm.trans eq.symm)).elim
      rcases hi2 with h1a | h2y
      · have h2b : h.v2 = b2 := by
          rcases (hHit h hh).2 with hb | hb | hb
          · exact (h1 (h1a.symm.trans hb)).elim
          · exact hb
          · exact (h3b hb).elim
        exact Or.inl ⟨hz, h1a, h2b⟩
      · have h1b : h.v1 = b1 := by
          rcases (hHit h hh).2 with hb | hb | hb
          · exact hb
          · exact (hy2b (h2y.symm.trans hb)).elim
          · exact (h3b hb).elim
        have h3a : h.v3 = a3 := by
          rcases (hHit h hh).1 with ha | ha | ha
          · exact (h1 (ha.symm.trans h1b)).elim
          · exact (hy2a (h2y.symm.trans ha)).elim
          · exact ha
        exact Or.inr (Or.inl ⟨hz, h1b, h2y, h3a⟩)
    · -- h.v4 = w4 (≠ z4): hits e1 at x1 or a2
      have hi1 : h.v1 = x1 ∨ h.v2 = a2 := by
        rcases hCore e1 he1H (Or.inr (Or.inl he1_1)) h hh with eq | eq | eq | eq
        · exact Or.inl eq.symm
        · exact Or.inr (eq.symm.trans he1_2)
        · exact (h3b (eq.symm.trans he1_3)).elim
        · exact (hzw (eq.trans hw)).elim
      rcases hi1 with h1x | h2a
      · have h2b : h.v2 = b2 := by
          rcases (hHit h hh).2 with hb | hb | hb
          · exact (hx1b (h1x.symm.trans hb)).elim
          · exact hb
          · exact (h3b hb).elim
        have h3a : h.v3 = a3 := by
          rcases (hHit h hh).1 with ha | ha | ha
          · exact (hx1a (h1x.symm.trans ha)).elim
          · exact (h2 (ha.symm.trans h2b)).elim
          · exact ha
        exact Or.inr (Or.inr (Or.inr ⟨hw, h1x, h2b, h3a⟩))
      · have h1b : h.v1 = b1 := by
          rcases (hHit h hh).2 with hb | hb | hb
          · exact hb
          · exact (h2 (h2a.symm.trans hb)).elim
          · exact (h3b hb).elim
        exact Or.inr (Or.inr (Or.inl ⟨hw, h1b, h2a⟩))
  -- Step 4: since {z4, w4} fails, pick hstar ∈ H with hstar.v4 ∉ {z4, w4} => hstar.v3 = b3!
  have hcov_zw : ¬ (⟨∅, ∅, ∅, {z4, w4}⟩ : Cover4 α β γ δ).Covers H := fun hc => by
    have := le_trans (tau4_le_of_cover hc)
      (by simp only [Cover4.card, Finset.card_empty, zero_add]; exact Finset.card_le_two)
    omega
  simp only [Cover4.Covers, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    false_or, not_forall, not_or] at hcov_zw
  rcases hcov_zw with ⟨hstar, hhstar, hs_nez, hs_new⟩
  have hs3 : hstar.v3 = b3 := by
    by_contra hne
    rcases hmiss_b3_v4 hstar hhstar hne with hz | hw
    · exact hs_nez hz
    · exact hs_new hw
  -- hstar hits A on part 1 or part 2
  have hs12 : hstar.v1 = a1 ∨ hstar.v2 = a2 := by
    rcases (hHit hstar hhstar).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (h3 (h.symm.trans hs3)).elim
  rcases hs12 with hs1 | hs2
  · -- Branch A: hstar.v1 = a1
    by_cases hW2 : ∃ w2 ∈ H, w2.v4 = w4 ∧ w2.v1 = x1 ∧ w2.v2 = b2 ∧ w2.v3 = a3
    · rcases hW2 with ⟨w2, hw2, hw2_4, hw2_1, hw2_2, hw2_3⟩
      -- hstar intersects w2 (in L1!) => hstar.v2 = b2 => hstar = (a1, b2, b3, u4) ∈ D_*!
      have hs2b : hstar.v2 = b2 := by
        rcases hCore w2 hw2 (Or.inr (Or.inl (hw2_1.symm ▸ he1_1))) hstar hhstar with eq | eq | eq | eq
        · exact (hx1a (hw2_1.symm.trans (eq.trans hs1))).elim
        · exact eq.symm.trans hw2_2
        · exact (h3 (hw2_3.symm.trans (eq.trans hs3))).elim
        · exact (hs_new (eq.symm.trans hw2_4)).elim
      have hsD : IsDoubleHit a1 b1 a2 b2 a3 b3 hstar := ⟨Or.inl hs1, Or.inr hs2b, Or.inr hs3⟩
      -- {b3, b2} covers ALL of H!
      have hcov : (⟨∅, {b2}, {b3}, ∅⟩ : Cover4 α β γ δ).Covers H := by
        intro h hh
        by_cases h3b : h.v3 = b3
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr h3b)))
        · rcases hclass h hh h3b with ⟨_, _, h2b⟩ | ⟨hz, h1b, h2y, h3a⟩ | ⟨hw, h1b, h2a⟩ | ⟨_, _, h2b, _⟩
          · exact Or.inr (Or.inl (Finset.mem_singleton.mpr h2b))
          · exfalso
            rcases hCore hstar hhstar (Or.inl hsD) h hh with eq | eq | eq | eq
            · exact h1 (hs1.symm.trans (eq.trans h1b))
            · exact hy2b (h2y.symm.trans (eq.symm.trans hs2b))
            · exact h3 (h3a.symm.trans (eq.symm.trans hs3))
            · exact hs_nez (eq.trans hz)
          · exfalso
            rcases hCore hstar hhstar (Or.inl hsD) h hh with eq | eq | eq | eq
            · exact h1 (hs1.symm.trans (eq.trans h1b))
            · exact h2 (h2a.symm.trans (eq.symm.trans hs2b))
            · exact h3b (eq.symm.trans hs3)
            · exact hs_new (eq.trans hw)
          · exact Or.inr (Or.inl (Finset.mem_singleton.mpr h2b))
      have : tau4 H ≤ 2 := le_trans (tau4_le_of_cover hcov) (by simp [Cover4.card])
      omega
    · -- W2 = ∅ => {a1, a2} fails only at some z2 ∈ Z2!
      have hcov_a12 : ¬ (⟨{a1}, {a2}, ∅, ∅⟩ : Cover4 α β γ δ).Covers H := fun hc => by
        have : tau4 H ≤ 2 := le_trans (tau4_le_of_cover hc) (by simp [Cover4.card]); omega
      simp only [Cover4.Covers, Finset.mem_singleton, Finset.notMem_empty, or_false,
        not_forall, not_or] at hcov_a12
      rcases hcov_a12 with ⟨z2, hz2, hz2_1a, hz2_2a⟩
      have hz2_3a : z2.v3 = a3 := by
        rcases (hHit z2 hz2).1 with h | h | h
        · exact (hz2_1a h).elim
        · exact (hz2_2a h).elim
        · exact h
      have hz2_3b : z2.v3 ≠ b3 := fun h => h3 (hz2_3a.symm.trans h)
      have hz2_Z2 : z2.v4 = z4 ∧ z2.v1 = b1 ∧ z2.v2 = y2 ∧ z2.v3 = a3 := by
        rcases hclass z2 hz2 hz2_3b with ⟨_, h1a, _⟩ | h | ⟨_, _, h2a⟩ | h
        · exact (hz2_1a h1a).elim
        · exact h
        · exact (hz2_2a h2a).elim
        · exact (hW2 ⟨z2, hz2, h⟩).elim
      -- hstar intersects z2 (in L2!) => hstar.v2 = y2 => hstar ∈ L2!
      have hs2y : hstar.v2 = y2 := by
        rcases hCore z2 hz2 (Or.inr (Or.inr (Or.inl (hz2_Z2.2.2.1.symm ▸ he2_2)))) hstar hhstar with eq | eq | eq | eq
        · exact (h1 (hs1.symm.trans (eq.symm.trans hz2_Z2.2.1))).elim
        · exact eq.symm.trans hz2_Z2.2.2.1
        · exact (h3 (hz2_3a.symm.trans (eq.trans hs3))).elim
        · exact (hs_nez (eq.symm.trans hz2_Z2.1)).elim
      -- Now {b3, z4} covers ALL of H!
      have hcov : (⟨∅, ∅, {b3}, {z4}⟩ : Cover4 α β γ δ).Covers H := by
        intro h hh
        by_cases h3b : h.v3 = b3
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr h3b)))
        · rcases hclass h hh h3b with ⟨hz, _, _⟩ | ⟨hz, _, _, _⟩ | ⟨hw, h1b, h2a⟩ | hW
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mpr hz)))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mpr hz)))
          · exfalso
            rcases hCore hstar hhstar (Or.inr (Or.inr (Or.inl (hs2y.symm ▸ he2_2)))) h hh with eq | eq | eq | eq
            · exact h1 (hs1.symm.trans (eq.trans h1b))
            · exact hy2a (hs2y.symm.trans (eq.trans h2a))
            · exact h3b (eq.symm.trans hs3)
            · exact hs_new (eq.trans hw)
          · exact (hW2 ⟨h, hh, hW⟩).elim
      have : tau4 H ≤ 2 := le_trans (tau4_le_of_cover hcov) (by simp [Cover4.card])
      omega
  · -- Branch B: hstar.v2 = a2 (completely symmetric to Branch A!)
    by_cases hZ2 : ∃ z2 ∈ H, z2.v4 = z4 ∧ z2.v1 = b1 ∧ z2.v2 = y2 ∧ z2.v3 = a3
    · rcases hZ2 with ⟨z2, hz2, hz2_4, hz2_1, hz2_2, hz2_3⟩
      have hs1b : hstar.v1 = b1 := by
        rcases hCore z2 hz2 (Or.inr (Or.inr (Or.inl (hz2_2.symm ▸ he2_2)))) hstar hhstar with eq | eq | eq | eq
        · exact eq.symm.trans hz2_1
        · exact (hy2a (hz2_2.symm.trans (eq.trans hs2))).elim
        · exact (h3 (hz2_3.symm.trans (eq.trans hs3))).elim
        · exact (hs_nez (eq.symm.trans hz2_4)).elim
      have hsD : IsDoubleHit a1 b1 a2 b2 a3 b3 hstar := ⟨Or.inr hs1b, Or.inl hs2, Or.inr hs3⟩
      -- {b1, b3} covers ALL of H!
      have hcov : (⟨{b1}, ∅, {b3}, ∅⟩ : Cover4 α β γ δ).Covers H := by
        intro h hh
        by_cases h3b : h.v3 = b3
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr h3b)))
        · rcases hclass h hh h3b with ⟨hz, h1a, h2b⟩ | ⟨_, h1b, _, _⟩ | ⟨_, h1b, _⟩ | ⟨hw, h1x, h2b, h3a⟩
          · exfalso
            rcases hCore hstar hhstar (Or.inl hsD) h hh with eq | eq | eq | eq
            · exact h1 (h1a.symm.trans (eq.symm.trans hs1b))
            · exact h2 (hs2.symm.trans (eq.trans h2b))
            · exact h3b (eq.symm.trans hs3)
            · exact hs_nez (eq.trans hz)
          · exact Or.inl (Finset.mem_singleton.mpr h1b)
          · exact Or.inl (Finset.mem_singleton.mpr h1b)
          · exfalso
            rcases hCore hstar hhstar (Or.inl hsD) h hh with eq | eq | eq | eq
            · exact hx1b (h1x.symm.trans (eq.symm.trans hs1b))
            · exact h2 (hs2.symm.trans (eq.trans h2b))
            · exact h3 (h3a.symm.trans (eq.symm.trans hs3))
            · exact hs_new (eq.trans hw)
      have : tau4 H ≤ 2 := le_trans (tau4_le_of_cover hcov) (by simp [Cover4.card])
      omega
    · -- Z2 = ∅ => {a1, a2} fails only at some w2 ∈ W2!
      have hcov_a12 : ¬ (⟨{a1}, {a2}, ∅, ∅⟩ : Cover4 α β γ δ).Covers H := fun hc => by
        have : tau4 H ≤ 2 := le_trans (tau4_le_of_cover hc) (by simp [Cover4.card]); omega
      simp only [Cover4.Covers, Finset.mem_singleton, Finset.notMem_empty, or_false,
        not_forall, not_or] at hcov_a12
      rcases hcov_a12 with ⟨w2, hw2, hw2_1a, hw2_2a⟩
      have hw2_3a : w2.v3 = a3 := by
        rcases (hHit w2 hw2).1 with h | h | h
        · exact (hw2_1a h).elim
        · exact (hw2_2a h).elim
        · exact h
      have hw2_3b : w2.v3 ≠ b3 := fun h => h3 (hw2_3a.symm.trans h)
      have hw2_W2 : w2.v4 = w4 ∧ w2.v1 = x1 ∧ w2.v2 = b2 ∧ w2.v3 = a3 := by
        rcases hclass w2 hw2 hw2_3b with ⟨_, h1a, _⟩ | h | ⟨_, _, h2a⟩ | h
        · exact (hw2_1a h1a).elim
        · exact (hZ2 ⟨w2, hw2, h⟩).elim
        · exact (hw2_2a h2a).elim
        · exact h
      -- hstar intersects w2 (in L1!) => hstar.v1 = x1 => hstar ∈ L1!
      have hs1x : hstar.v1 = x1 := by
        rcases hCore w2 hw2 (Or.inr (Or.inl (hw2_W2.2.1.symm ▸ he1_1))) hstar hhstar with eq | eq | eq | eq
        · exact eq.symm.trans hw2_W2.2.1
        · exact (h2 (hs2.symm.trans (eq.symm.trans hw2_W2.2.2.1))).elim
        · exact (h3 (hw2_3a.symm.trans (eq.trans hs3))).elim
        · exact (hs_new (eq.symm.trans hw2_W2.1)).elim
      -- Now {b3, w4} covers ALL of H!
      have hcov : (⟨∅, ∅, {b3}, {w4}⟩ : Cover4 α β γ δ).Covers H := by
        intro h hh
        by_cases h3b : h.v3 = b3
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr h3b)))
        · rcases hclass h hh h3b with ⟨hz, h1a, h2b⟩ | hZ | ⟨hw, _, _⟩ | ⟨hw, _, _, _⟩
          · exfalso
            rcases hCore hstar hhstar (Or.inr (Or.inl (hs1x.symm ▸ he1_1))) h hh with eq | eq | eq | eq
            · exact hx1a (hs1x.symm.trans (eq.trans h1a))
            · exact h2 (hs2.symm.trans (eq.trans h2b))
            · exact h3b (eq.symm.trans hs3)
            · exact hs_nez (eq.trans hz)
          · exact (hZ2 ⟨h, hh, hZ⟩).elim
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mpr hw)))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mpr hw)))
      have : tau4 H ≤ 2 := le_trans (tau4_le_of_cover hcov) (by simp [Cover4.card])
      omega

/-- **Lemma 4(a) Step 2 (both Subcases 2a and 2b):**
    If `τ(H) ≥ 3`, then `L1` and `L2` cannot both be nonempty. -/
private lemma step2_not_both_L1_L2
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    {U1 : Finset α} {U2 : Finset β} {U3 : Finset γ}
    (ha1U : a1 ∈ U1) (hb1U : b1 ∈ U1) (ha2U : a2 ∈ U2) (hb2U : b2 ∈ U2)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e)
    (hCore : CoreIntersect a1 b1 a2 b2 a3 b3 U1 U2 U3 H)
    (htauH : 3 ≤ tau4 H)
    (hL1 : (H.filter (fun e => e.v1 ∉ U1)).Nonempty)
    (hL2 : (H.filter (fun e => e.v2 ∉ U2)).Nonempty) : False := by
  obtain ⟨e1, he1⟩ := hL1
  obtain ⟨e2, he2⟩ := hL2
  have he1H := (Finset.mem_filter.mp he1).1
  have he1_1 := (Finset.mem_filter.mp he1).2
  have he2H := (Finset.mem_filter.mp he2).1
  have he2_2 := (Finset.mem_filter.mp he2).2
  -- Helper: handle the normalized case e1 = (x1, a2, b3, z4) with ANY e2 ∈ L2!
  have hnorm : ∀ (a1' b1' : α) (a2' b2' : β) (a3' b3' : γ),
      a1' ∈ U1 → b1' ∈ U1 → a2' ∈ U2 → b2' ∈ U2 →
      a1' ≠ b1' → a2' ≠ b2' → a3' ≠ b3' →
      (∀ e ∈ H, HitsTriple a1' a2' a3' e ∧ HitsTriple b1' b2' b3' e) →
      CoreIntersect a1' b1' a2' b2' a3' b3' U1 U2 U3 H →
      e1.v2 = a2' → e1.v3 = b3' → False := by
    intro a1' b1' a2' b2' a3' b3' ha1' hb1' ha2' hb2' h1' h2' h3' hHit' hCore' he12' he13'
    have hnea2 : e2.v2 ≠ a2' := fun h => he2_2 (h ▸ ha2')
    have hneb2 : e2.v2 ≠ b2' := fun h => he2_2 (h ▸ hb2')
    have he2_pat : (e2.v1 = a1' ∧ e2.v3 = b3') ∨ (e2.v1 = b1' ∧ e2.v3 = a3') := by
      rcases (hHit' e2 he2H).1 with h | h | h
      · rcases (hHit' e2 he2H).2 with hb | hb | hb
        · exact (h1' (h.symm.trans hb)).elim
        · exact (hneb2 hb).elim
        · exact Or.inl ⟨h, hb⟩
      · exact (hnea2 h).elim
      · rcases (hHit' e2 he2H).2 with hb | hb | hb
        · exact Or.inr ⟨hb, h⟩
        · exact (hneb2 hb).elim
        · exact (h3' (h.symm.trans hb)).elim
    rcases he2_pat with ⟨he21', he23'⟩ | ⟨he21', he23'⟩
    · -- Directly Subcase 2b!
      exact step2b_impossible ha1' hb1' ha2' hb2' h1' h2' h3' hHit' hCore' htauH
        he1H he1_1 he12' he13' he2H he21' he2_2 he23'
    · -- Subcase 2a: e1 = (x1, a2', b3', z4), e2 = (b1', y2, a3', w4) => w4 = z4!
      have hx1a' : e1.v1 ≠ a1' := fun h => he1_1 (h ▸ ha1')
      have hx1b' : e1.v1 ≠ b1' := fun h => he1_1 (h ▸ hb1')
      have hwz : e2.v4 = e1.v4 := by
        rcases hCore' e1 he1H (Or.inr (Or.inl he1_1)) e2 he2H with eq | eq | eq | eq
        · exact (hx1b' (eq.trans he21')).elim
        · exact (hnea2 (eq.symm.trans he12')).elim
        · exact (h3' (he23'.symm.trans (eq.symm.trans he13'))).elim
        · exact eq.symm
      -- {b1', z4} fails to cover H => pick r ∈ H with r.v1 ≠ b1' and r.v4 ≠ z4!
      have hcov : ¬ (⟨{b1'}, ∅, ∅, {e1.v4}⟩ : Cover4 α β γ δ).Covers H := fun hc => by
        have : tau4 H ≤ 2 := le_trans (tau4_le_of_cover hc) (by simp [Cover4.card]); omega
      simp only [Cover4.Covers, Finset.mem_singleton, Finset.notMem_empty, false_or,
        not_forall, not_or] at hcov
      rcases hcov with ⟨r, hr, hr1b, hr4z⟩
      have hi2 : r.v2 = e2.v2 ∨ r.v3 = a3' := by
        rcases hCore' e2 he2H (Or.inr (Or.inr (Or.inl he2_2))) r hr with eq | eq | eq | eq
        · exact (hr1b (eq.symm.trans he21')).elim
        · exact Or.inl eq.symm
        · exact Or.inr (eq.symm.trans he23')
        · exact (hr4z (eq.symm.trans hwz)).elim
      have hi1 : r.v1 = e1.v1 ∨ r.v2 = a2' ∨ r.v3 = b3' := by
        rcases hCore' e1 he1H (Or.inr (Or.inl he1_1)) r hr with eq | eq | eq | eq
        · exact Or.inl eq.symm
        · exact Or.inr (Or.inl (eq.symm.trans he12'))
        · exact Or.inr (Or.inr (eq.symm.trans he13'))
        · exact (hr4z eq.symm).elim
      rcases hi2 with hr2y | hr3a
      · rcases hi1 with hr1x | hr2a | hr3b
        · -- r.v1 = x1, r.v2 = y2 => hits A at a3' and B at b3', impossible!
          have ha3 : r.v3 = a3' := by
            rcases (hHit' r hr).1 with h | h | h
            · exact (hx1a' (hr1x.symm.trans h)).elim
            · exact (hnea2 (hr2y.symm.trans h)).elim
            · exact h
          have hb3 : r.v3 = b3' := by
            rcases (hHit' r hr).2 with h | h | h
            · exact (hx1b' (hr1x.symm.trans h)).elim
            · exact (hneb2 (hr2y.symm.trans h)).elim
            · exact h
          exact h3' (ha3.symm.trans hb3)
        · exact hnea2 (hr2y.symm.trans hr2a)
        · -- r.v2 = y2, r.v3 = b3' => hits A at a1' => (e1, r) is Subcase 2b!
          have hr1a : r.v1 = a1' := by
            rcases (hHit' r hr).1 with h | h | h
            · exact h
            · exact (hnea2 (hr2y.symm.trans h)).elim
            · exact (h3' (h.symm.trans hr3b)).elim
          exact step2b_impossible ha1' hb1' ha2' hb2' h1' h2' h3' hHit' hCore' htauH
            he1H he1_1 he12' he13' hr hr1a (hr2y.symm ▸ he2_2) hr3b
      · rcases hi1 with hr1x | hr2a | hr3b
        · -- r.v1 = x1, r.v3 = a3' => hits B at b2' => (r, e2) is Subcase 2b with A↔B swapped!
          have hr2b : r.v2 = b2' := by
            rcases (hHit' r hr).2 with h | h | h
            · exact (hx1b' (hr1x.symm.trans h)).elim
            · exact h
            · exact (h3' (hr3a.symm.trans h)).elim
          have hHitBA : ∀ e ∈ H, HitsTriple b1' b2' b3' e ∧ HitsTriple a1' a2' a3' e :=
            fun e he => ⟨(hHit' e he).2, (hHit' e he).1⟩
          have hCoreBA : CoreIntersect b1' a1' b2' a2' b3' a3' U1 U2 U3 H := by
            intro e he hc f hf
            apply hCore' e he _ f hf
            rcases hc with ⟨c1, c2, c3⟩ | c1 | c2 | c3
            · exact Or.inl ⟨c1.symm, c2.symm, c3.symm⟩
            · exact Or.inr (Or.inl c1)
            · exact Or.inr (Or.inr (Or.inl c2))
            · exact Or.inr (Or.inr (Or.inr c3))
          exact step2b_impossible hb1' ha1' hb2' ha2' h1'.symm h2'.symm h3'.symm hHitBA hCoreBA htauH
            hr (hr1x.symm ▸ he1_1) hr2b hr3a he2H he21' he2_2 he23'
        · -- r.v2 = a2', r.v3 = a3' => hits B at b1', contradicting hr1b!
          rcases (hHit' r hr).2 with h | h | h
          · exact hr1b h
          · exact h2' (hr2a.symm.trans h)
          · exact h3' (hr3a.symm.trans h)
        · exact h3' (hr3a.symm.trans hr3b)
  rcases L1_pattern ha1U hb1U h2 h3 hHit he1H he1_1 with ⟨he12, he13⟩ | ⟨he12, he13⟩
  · exact hnorm a1 b1 a2 b2 a3 b3 ha1U hb1U ha2U hb2U h1 h2 h3 hHit hCore he12 he13
  · have hHitBA : ∀ e ∈ H, HitsTriple b1 b2 b3 e ∧ HitsTriple a1 a2 a3 e :=
      fun e he => ⟨(hHit e he).2, (hHit e he).1⟩
    have hCoreBA : CoreIntersect b1 a1 b2 a2 b3 a3 U1 U2 U3 H := by
      intro e he hc f hf
      apply hCore e he _ f hf
      rcases hc with ⟨c1, c2, c3⟩ | c1 | c2 | c3
      · exact Or.inl ⟨c1.symm, c2.symm, c3.symm⟩
      · exact Or.inr (Or.inl c1)
      · exact Or.inr (Or.inr (Or.inl c2))
      · exact Or.inr (Or.inr (Or.inr c3))
    exact hnorm b1 a1 b2 a2 b3 a3 hb1U ha1U hb2U ha2U h1.symm h2.symm h3.symm hHitBA hCoreBA he12 he13

/-- **Lemma 4(a) (Tight Leakage Bound when `τ(H) ≥ 3`):**
    If `τ(H) ≥ 3`, then `τ(L₁) + τ(L₂) + τ(L₃) ≤ 1`. -/
theorem one_pair_local_tau3
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    {U1 : Finset α} {U2 : Finset β} {U3 : Finset γ}
    (ha1U : a1 ∈ U1) (hb1U : b1 ∈ U1)
    (ha2U : a2 ∈ U2) (hb2U : b2 ∈ U2)
    (ha3U : a3 ∈ U3) (hb3U : b3 ∈ U3)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e)
    (hCore : CoreIntersect a1 b1 a2 b2 a3 b3 U1 U2 U3 H)
    (htauH : 3 ≤ tau4 H) :
    tau4 (H.filter (fun e => e.v1 ∉ U1)) +
    tau4 (H.filter (fun e => e.v2 ∉ U2)) +
    tau4 (H.filter (fun e => e.v3 ∉ U3)) ≤ 1 := by
  let L1 := H.filter (fun e => e.v1 ∉ U1)
  let L2 := H.filter (fun e => e.v2 ∉ U2)
  let L3 := H.filter (fun e => e.v3 ∉ U3)
  -- Setup rotations H1 and H2
  let H1 := H.image rotE
  have hHit1 : ∀ e ∈ H1, HitsTriple a2 a3 a1 e ∧ HitsTriple b2 b3 b1 e := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    constructor
    · rcases (hHit e' he').1 with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (hHit e' he').2 with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hCore1 : CoreIntersect a2 b2 a3 b3 a1 b1 U2 U3 U1 H1 := coreIntersect_rot hCore
  have htauH1 : 3 ≤ tau4 H1 := by rw [tau4_rotE_eq]; exact htauH
  let H2 := H1.image rotE
  have hHit2 : ∀ e ∈ H2, HitsTriple a3 a1 a2 e ∧ HitsTriple b3 b1 b2 e := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    constructor
    · rcases (hHit1 e' he').1 with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (hHit1 e' he').2 with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hCore2 : CoreIntersect a3 b3 a1 b1 a2 b2 U3 U1 U2 H2 := coreIntersect_rot hCore1
  have htauH2 : 3 ≤ tau4 H2 := by rw [tau4_rotE_eq]; exact htauH1
  -- Filter transfer equalities
  have hH1_1 : H1.filter (fun e => e.v1 ∉ U2) = L2.image rotE := by
    ext e; simp only [H1, L2, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e', he', rfl⟩, h⟩; exact ⟨e', ⟨he', h⟩, rfl⟩
    · rintro ⟨e', ⟨he', h⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, h⟩
  have hH1_2 : H1.filter (fun e => e.v2 ∉ U3) = L3.image rotE := by
    ext e; simp only [H1, L3, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e', he', rfl⟩, h⟩; exact ⟨e', ⟨he', h⟩, rfl⟩
    · rintro ⟨e', ⟨he', h⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, h⟩
  have hH1_3 : H1.filter (fun e => e.v3 ∉ U1) = L1.image rotE := by
    ext e; simp only [H1, L1, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e', he', rfl⟩, h⟩; exact ⟨e', ⟨he', h⟩, rfl⟩
    · rintro ⟨e', ⟨he', h⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, h⟩
  have hH2_1 : H2.filter (fun e => e.v1 ∉ U3) = (L3.image rotE).image rotE := by
    rw [← hH1_2]; ext e; simp only [H2, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e', he', rfl⟩, h⟩; exact ⟨e', ⟨he', h⟩, rfl⟩
    · rintro ⟨e', ⟨he', h⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, h⟩
  have hH2_2 : H2.filter (fun e => e.v2 ∉ U1) = (L1.image rotE).image rotE := by
    rw [← hH1_3]; ext e; simp only [H2, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e', he', rfl⟩, h⟩; exact ⟨e', ⟨he', h⟩, rfl⟩
    · rintro ⟨e', ⟨he', h⟩, rfl⟩; exact ⟨⟨e', he', rfl⟩, h⟩
  -- Step 1 gives tau(Lc) ≤ 1 for all c ∈ {1, 2, 3}
  have ht1 : tau4 L1 ≤ 1 := step1_tau_L1_le_one ha1U hb1U h1 h2 h3 hHit hCore htauH
  have ht2 : tau4 L2 ≤ 1 := by
    have := step1_tau_L1_le_one ha2U hb2U h2 h3 h1 hHit1 hCore1 htauH1
    rw [hH1_1, tau4_rotE_eq] at this; exact this
  have ht3 : tau4 L3 ≤ 1 := by
    have := step1_tau_L1_le_one ha3U hb3U h3 h1 h2 hHit2 hCore2 htauH2
    rw [hH2_1, tau4_rotE_eq, tau4_rotE_eq] at this; exact this
  -- Step 2 gives at most one of L1, L2, L3 is nonempty!
  by_cases h1ne : L1.Nonempty
  · have h2e : L2 = ∅ := by
      by_contra h2ne
      exact step2_not_both_L1_L2 ha1U hb1U ha2U hb2U h1 h2 h3 hHit hCore htauH h1ne
        (Finset.nonempty_iff_ne_empty.mpr h2ne)
    have h3e : L3 = ∅ := by
      by_contra h3ne
      have h3ne' : (H2.filter (fun e => e.v1 ∉ U3)).Nonempty := by
        rw [hH2_1]; exact ((Finset.nonempty_iff_ne_empty.mpr h3ne).image rotE).image rotE
      have h1ne' : (H2.filter (fun e => e.v2 ∉ U1)).Nonempty := by
        rw [hH2_2]; exact (h1ne.image rotE).image rotE
      exact step2_not_both_L1_L2 ha3U hb3U ha1U hb1U h3 h1 h2 hHit2 hCore2 htauH2 h3ne' h1ne'
    change tau4 L1 + tau4 L2 + tau4 L3 ≤ 1
    rw [h2e, h3e, tau4_empty]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h1ne
    by_cases h2ne : L2.Nonempty
    · have h3e : L3 = ∅ := by
        by_contra h3ne
        have h2ne' : (H1.filter (fun e => e.v1 ∉ U2)).Nonempty := by
          rw [hH1_1]; exact h2ne.image rotE
        have h3ne' : (H1.filter (fun e => e.v2 ∉ U3)).Nonempty := by
          rw [hH1_2]; exact (Finset.nonempty_iff_ne_empty.mpr h3ne).image rotE
        exact step2_not_both_L1_L2 ha2U hb2U ha3U hb3U h2 h3 h1 hHit1 hCore1 htauH1 h2ne' h3ne'
      change tau4 L1 + tau4 L2 + tau4 L3 ≤ 1
      rw [h1ne, h3e, tau4_empty]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h2ne
      change tau4 L1 + tau4 L2 + tau4 L3 ≤ 1
      rw [h1ne, h2ne, tau4_empty]; omega

end OnePairLocal

end Ryser4
