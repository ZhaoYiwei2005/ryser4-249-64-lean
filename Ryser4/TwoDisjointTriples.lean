import Ryser4.Defs

/-!
# The Two-Disjoint-Triples Lemma (Lemma 3) and Gyárfás's `(4,1)` Theorem

Let `H` be a finite intersecting 4-partite 4-uniform hypergraph (`IsIntersecting4 H`).
Suppose there exist two vertex-disjoint triples `A = (a₁, a₂, a₃)` and `B = (b₁, b₂, b₃)`
in `V₁ ⊔ V₂ ⊔ V₃` such that every edge of `H` intersects both `A` and `B`.
Then `τ(H) ≤ 2`.

As an immediate 10-line corollary, we also obtain Gyárfás's theorem for `(4, 1)`:
every intersecting finite 4-partite 4-uniform hypergraph satisfies `τ(H) ≤ 3`.
-/

namespace Ryser4

/-- An edge `e` hits the triple `(a₁, a₂, a₃)` on the first three parts. -/
def HitsTriple {α β γ δ : Type*} (a1 : α) (a2 : β) (a3 : γ) (e : Edge4 α β γ δ) : Prop :=
  e.v1 = a1 ∨ e.v2 = a2 ∨ e.v3 = a3

section TwoDisjointTriples

variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

private def isP12 (a1 : α) (b2 : β) (a3 b3 : γ) (e : Edge4 α β γ δ) : Prop :=
  e.v1 = a1 ∧ e.v2 = b2 ∧ e.v3 ≠ a3 ∧ e.v3 ≠ b3

private def isP23 (a1 b1 : α) (a2 : β) (b3 : γ) (e : Edge4 α β γ δ) : Prop :=
  e.v2 = a2 ∧ e.v3 = b3 ∧ e.v1 ≠ a1 ∧ e.v1 ≠ b1

private def isP31 (b1 : α) (a2 b2 : β) (a3 : γ) (e : Edge4 α β γ δ) : Prop :=
  e.v1 = b1 ∧ e.v3 = a3 ∧ e.v2 ≠ a2 ∧ e.v2 ≠ b2

private def isQ13 (a1 : α) (a2 b2 : β) (b3 : γ) (e : Edge4 α β γ δ) : Prop :=
  e.v1 = a1 ∧ e.v3 = b3 ∧ e.v2 ≠ a2 ∧ e.v2 ≠ b2

private def isQ32 (a1 b1 : α) (b2 : β) (a3 : γ) (e : Edge4 α β γ δ) : Prop :=
  e.v2 = b2 ∧ e.v3 = a3 ∧ e.v1 ≠ a1 ∧ e.v1 ≠ b1

private def isQ21 (b1 : α) (a2 : β) (a3 b3 : γ) (e : Edge4 α β γ δ) : Prop :=
  e.v1 = b1 ∧ e.v2 = a2 ∧ e.v3 ≠ a3 ∧ e.v3 ≠ b3

/-- Helper: `tau4 H ≤ 2` from an explicit cover of card ≤ 2. -/
private lemma tau4_le_two_of_cover {H : HGraph4 α β γ δ} {C : Cover4 α β γ δ}
    (hcov : C.Covers H) (hcard : C.card ≤ 2) : tau4 H ≤ 2 :=
  le_trans (tau4_le_of_cover hcov) hcard

/-- Case 1 (3-P case): all three classes `P12`, `P23`, `P31` are nonempty. -/
private lemma two_disjoint_triples_3P
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hInt : IsIntersecting4 H)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e)
    {p1 p2 p3 : Edge4 α β γ δ}
    (hp1 : p1 ∈ H) (hP1 : isP12 a1 b2 a3 b3 p1)
    (hp2 : p2 ∈ H) (hP2 : isP23 a1 b1 a2 b3 p2)
    (hp3 : p3 ∈ H) (hP3 : isP31 b1 a2 b2 a3 p3) :
    tau4 H ≤ 2 := by
  let z4 := p1.v4
  have hz2 : p2.v4 = z4 := by
    rcases hInt p1 hp1 p2 hp2 with h | h | h | h
    · exact (hP2.2.2.1 (h.symm.trans hP1.1)).elim
    · exact (h2 (hP2.1.symm.trans (h.symm.trans hP1.2.1))).elim
    · exact (hP1.2.2.2 (h.trans hP2.2.1)).elim
    · exact h.symm
  have hz3 : p3.v4 = z4 := by
    rcases hInt p1 hp1 p3 hp3 with h | h | h | h
    · exact (h1 (hP1.1.symm.trans (h.trans hP3.1))).elim
    · exact (hP3.2.2.2 (h.symm.trans hP1.2.1)).elim
    · exact (hP1.2.2.1 (h.trans hP3.2.1)).elim
    · exact h.symm
  -- Every edge missing z4 belongs to Q13 ∪ Q32 ∪ Q21
  have hQ : ∀ e ∈ H, e.v4 ≠ z4 →
      isQ13 a1 a2 b2 b3 e ∨ isQ32 a1 b1 b2 a3 e ∨ isQ21 b1 a2 a3 b3 e := by
    intro e he hne
    have hA := (hHit e he).1
    have hB := (hHit e he).2
    have hi1 : e.v1 = a1 ∨ e.v2 = b2 ∨ e.v3 = p1.v3 := by
      rcases hInt e he p1 hp1 with h | h | h | h
      · exact Or.inl (h.trans hP1.1)
      · exact Or.inr (Or.inl (h.trans hP1.2.1))
      · exact Or.inr (Or.inr h)
      · exact (hne h).elim
    have hi2 : e.v1 = p2.v1 ∨ e.v2 = a2 ∨ e.v3 = b3 := by
      rcases hInt e he p2 hp2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (h.trans hP2.1))
      · exact Or.inr (Or.inr (h.trans hP2.2.1))
      · exact (hne (h.trans hz2)).elim
    have hi3 : e.v1 = b1 ∨ e.v2 = p3.v2 ∨ e.v3 = a3 := by
      rcases hInt e he p3 hp3 with h | h | h | h
      · exact Or.inl (h.trans hP3.1)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (h.trans hP3.2.1))
      · exact (hne (h.trans hz3)).elim
    rcases hi1 with hv1 | hv2 | hv3
    · -- e.v1 = a1
      rcases hi2 with h21 | h22 | h23
      · exact (hP2.2.2.1 (h21.symm.trans hv1)).elim
      · -- e.v1 = a1, e.v2 = a2; hits B => e.v3 = b3; misses p3 => impossible
        have he3 : e.v3 = b3 := by
          rcases hB with h | h | h
          · exact (h1 (hv1.symm.trans h)).elim
          · exact (h2 (h22.symm.trans h)).elim
          · exact h
        rcases hi3 with h | h | h
        · exact (h1 (hv1.symm.trans h)).elim
        · exact (hP3.2.2.1 (h.symm.trans h22)).elim
        · exact (h3 (h.symm.trans he3)).elim
      · -- e.v1 = a1, e.v3 = b3; hits p3 => e.v2 = p3.v2
        rcases hi3 with h | h | h
        · exact (h1 (hv1.symm.trans h)).elim
        · exact Or.inl ⟨hv1, h23, fun hc => hP3.2.2.1 (h.symm.trans hc),
            fun hc => hP3.2.2.2 (h.symm.trans hc)⟩
        · exact (h3 (h.symm.trans h23)).elim
    · -- e.v2 = b2
      rcases hi3 with h31 | h32 | h33
      · -- e.v2 = b2, e.v1 = b1; hits A => e.v3 = a3; misses p2 => impossible
        have he3 : e.v3 = a3 := by
          rcases hA with h | h | h
          · exact (h1 (h.symm.trans h31)).elim
          · exact (h2 (h.symm.trans hv2)).elim
          · exact h
        rcases hi2 with h | h | h
        · exact (hP2.2.2.2 (h.symm.trans h31)).elim
        · exact (h2 (h.symm.trans hv2)).elim
        · exact (h3 (he3.symm.trans h)).elim
      · exact (hP3.2.2.2 (h32.symm.trans hv2)).elim
      · -- e.v2 = b2, e.v3 = a3; hits p2 => e.v1 = p2.v1
        rcases hi2 with h | h | h
        · exact Or.inr (Or.inl ⟨hv2, h33, fun hc => hP2.2.2.1 (h.symm.trans hc),
            fun hc => hP2.2.2.2 (h.symm.trans hc)⟩)
        · exact (h2 (h.symm.trans hv2)).elim
        · exact (h3 (h33.symm.trans h)).elim
    · -- e.v3 = p1.v3 (not a3, not b3)
      have hne3a : e.v3 ≠ a3 := fun h => hP1.2.2.1 (hv3.symm.trans h)
      have hne3b : e.v3 ≠ b3 := fun h => hP1.2.2.2 (hv3.symm.trans h)
      rcases hi2 with h21 | h22 | h23
      · -- e.v1 = p2.v1 (not a1, not b1); can't hit both a2 and b2
        have hne1a : e.v1 ≠ a1 := fun h => hP2.2.2.1 (h21.symm.trans h)
        have hne1b : e.v1 ≠ b1 := fun h => hP2.2.2.2 (h21.symm.trans h)
        have h2a : e.v2 = a2 := by rcases hA with h | h | h; exact (hne1a h).elim; exact h; exact (hne3a h).elim
        have h2b : e.v2 = b2 := by rcases hB with h | h | h; exact (hne1b h).elim; exact h; exact (hne3b h).elim
        exact (h2 (h2a.symm.trans h2b)).elim
      · -- e.v2 = a2; hits B => e.v1 = b1 => Q21
        have he1 : e.v1 = b1 := by
          rcases hB with h | h | h
          · exact h
          · exact (h2 (h22.symm.trans h)).elim
          · exact (hne3b h).elim
        exact Or.inr (Or.inr ⟨he1, h22, hne3a, hne3b⟩)
      · exact (hne3b h23).elim
  -- Helper: two Q-edges in distinct classes force equal v4
  have hQ13_Q32 : ∀ e ∈ H, isQ13 a1 a2 b2 b3 e → ∀ f ∈ H, isQ32 a1 b1 b2 a3 f → e.v4 = f.v4 := by
    intro e he hqe f hf hqf
    rcases hInt e he f hf with h | h | h | h
    · exact (hqf.2.2.1 (h.symm.trans hqe.1)).elim
    · exact (hqe.2.2.2 (h.trans hqf.1)).elim
    · exact (h3 (hqf.2.1.symm.trans (h.symm.trans hqe.2.1))).elim
    · exact h
  have hQ13_Q21 : ∀ e ∈ H, isQ13 a1 a2 b2 b3 e → ∀ f ∈ H, isQ21 b1 a2 a3 b3 f → e.v4 = f.v4 := by
    intro e he hqe f hf hqf
    rcases hInt e he f hf with h | h | h | h
    · exact (h1 (hqe.1.symm.trans (h.trans hqf.1))).elim
    · exact (hqe.2.2.1 (h.trans hqf.2.1)).elim
    · exact (hqf.2.2.2 (h.symm.trans hqe.2.1)).elim
    · exact h
  have hQ32_Q21 : ∀ e ∈ H, isQ32 a1 b1 b2 a3 e → ∀ f ∈ H, isQ21 b1 a2 a3 b3 f → e.v4 = f.v4 := by
    intro e he hqe f hf hqf
    rcases hInt e he f hf with h | h | h | h
    · exact (hqe.2.2.2 (h.trans hqf.1)).elim
    · exact (h2 (hqf.2.1.symm.trans (h.symm.trans hqe.1))).elim
    · exact (hqf.2.2.1 (h.symm.trans hqe.2.1)).elim
    · exact h
  by_cases h13 : ∃ e ∈ H, e.v4 ≠ z4 ∧ isQ13 a1 a2 b2 b3 e
  · rcases h13 with ⟨q13, hq13H, _, hq13⟩
    by_cases h32 : ∃ e ∈ H, e.v4 ≠ z4 ∧ isQ32 a1 b1 b2 a3 e
    · rcases h32 with ⟨q32, hq32H, _, hq32⟩
      let w4 := q13.v4
      have hw : q32.v4 = w4 := (hQ13_Q32 q13 hq13H hq13 q32 hq32H hq32).symm
      refine tau4_le_two_of_cover (C := ⟨∅, ∅, ∅, {z4, w4}⟩) ?_ ?_
      · intro e he
        by_cases hz : e.v4 = z4
        · exact Or.inr (Or.inr (Or.inr (by simp [hz])))
        · right; right; right
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          rcases hQ e he hz with h | h | h
          · exact (hQ13_Q32 e he h q32 hq32H hq32).trans hw
          · exact (hQ13_Q32 q13 hq13H hq13 e he h).symm
          · exact (hQ13_Q21 q13 hq13H hq13 e he h).symm
      · simp only [Cover4.card, Finset.card_empty, zero_add]
        exact Finset.card_le_two
    · by_cases h21 : ∃ e ∈ H, e.v4 ≠ z4 ∧ isQ21 b1 a2 a3 b3 e
      · rcases h21 with ⟨q21, hq21H, _, hq21⟩
        let w4 := q13.v4
        have hw : q21.v4 = w4 := (hQ13_Q21 q13 hq13H hq13 q21 hq21H hq21).symm
        refine tau4_le_two_of_cover (C := ⟨∅, ∅, ∅, {z4, w4}⟩) ?_ ?_
        · intro e he
          by_cases hz : e.v4 = z4
          · exact Or.inr (Or.inr (Or.inr (by simp [hz])))
          · right; right; right
            simp only [Finset.mem_insert, Finset.mem_singleton]
            right
            rcases hQ e he hz with h | h | h
            · exact (hQ13_Q21 e he h q21 hq21H hq21).trans hw
            · exact (h32 ⟨e, he, hz, h⟩).elim
            · exact (hQ13_Q21 q13 hq13H hq13 e he h).symm
        · simp only [Cover4.card, Finset.card_empty, zero_add]
          exact Finset.card_le_two
      · -- Only Q13 appears outside z4 => {a1, z4} covers H
        refine tau4_le_two_of_cover (C := ⟨{a1}, ∅, ∅, {z4}⟩) ?_ (by simp [Cover4.card])
        intro e he
        by_cases hz : e.v4 = z4
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mpr hz)))
        · rcases hQ e he hz with h | h | h
          · exact Or.inl (Finset.mem_singleton.mpr h.1)
          · exact (h32 ⟨e, he, hz, h⟩).elim
          · exact (h21 ⟨e, he, hz, h⟩).elim
  · -- No Q13 outside z4
    by_cases h32 : ∃ e ∈ H, e.v4 ≠ z4 ∧ isQ32 a1 b1 b2 a3 e
    · rcases h32 with ⟨q32, hq32H, _, hq32⟩
      by_cases h21 : ∃ e ∈ H, e.v4 ≠ z4 ∧ isQ21 b1 a2 a3 b3 e
      · rcases h21 with ⟨q21, hq21H, _, hq21⟩
        let w4 := q32.v4
        have hw : q21.v4 = w4 := (hQ32_Q21 q32 hq32H hq32 q21 hq21H hq21).symm
        refine tau4_le_two_of_cover (C := ⟨∅, ∅, ∅, {z4, w4}⟩) ?_ ?_
        · intro e he
          by_cases hz : e.v4 = z4
          · exact Or.inr (Or.inr (Or.inr (by simp [hz])))
          · right; right; right
            simp only [Finset.mem_insert, Finset.mem_singleton]
            right
            rcases hQ e he hz with h | h | h
            · exact (h13 ⟨e, he, hz, h⟩).elim
            · exact (hQ32_Q21 e he h q21 hq21H hq21).trans hw
            · exact (hQ32_Q21 q32 hq32H hq32 e he h).symm
        · simp only [Cover4.card, Finset.card_empty, zero_add]
          exact Finset.card_le_two
      · -- Only Q32 appears outside z4 => {b2, z4} covers H
        refine tau4_le_two_of_cover (C := ⟨∅, {b2}, ∅, {z4}⟩) ?_ (by simp [Cover4.card])
        intro e he
        by_cases hz : e.v4 = z4
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mpr hz)))
        · rcases hQ e he hz with h | h | h
          · exact (h13 ⟨e, he, hz, h⟩).elim
          · exact Or.inr (Or.inl (Finset.mem_singleton.mpr h.1))
          · exact (h21 ⟨e, he, hz, h⟩).elim
    · -- Only Q21 (if any) appears outside z4 => {b1, z4} covers H
      refine tau4_le_two_of_cover (C := ⟨{b1}, ∅, ∅, {z4}⟩) ?_ (by simp [Cover4.card])
      intro e he
      by_cases hz : e.v4 = z4
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mpr hz)))
      · rcases hQ e he hz with h | h | h
        · exact (h13 ⟨e, he, hz, h⟩).elim
        · exact (h32 ⟨e, he, hz, h⟩).elim
        · exact Or.inl (Finset.mem_singleton.mpr h.1)

/-- Case 2 (2-P + 1-Q case): `P12`, `P23`, `Q13` are nonempty. -/
private lemma two_disjoint_triples_2P1Q
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hInt : IsIntersecting4 H)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e)
    {p1 p2 q3 : Edge4 α β γ δ}
    (hp1 : p1 ∈ H) (hP1 : isP12 a1 b2 a3 b3 p1)
    (hp2 : p2 ∈ H) (hP2 : isP23 a1 b1 a2 b3 p2)
    (hq3 : q3 ∈ H) (hQ3 : isQ13 a1 a2 b2 b3 q3) :
    tau4 H ≤ 2 := by
  by_cases hP3_ex : ∃ p3 ∈ H, isP31 b1 a2 b2 a3 p3
  · rcases hP3_ex with ⟨p3, hp3, hP3⟩
    exact two_disjoint_triples_3P h1 h2 h3 hInt hHit hp1 hP1 hp2 hP2 hp3 hP3
  let z4 := p1.v4
  have hz2 : p2.v4 = z4 := by
    rcases hInt p1 hp1 p2 hp2 with h | h | h | h
    · exact (hP2.2.2.1 (h.symm.trans hP1.1)).elim
    · exact (h2 (hP2.1.symm.trans (h.symm.trans hP1.2.1))).elim
    · exact (hP1.2.2.2 (h.trans hP2.2.1)).elim
    · exact h.symm
  -- Classify any edge e ∈ H with e.v4 ≠ z4 and e.v3 ≠ b3: must be in Q32 ∪ Q21
  have hmiss_zb : ∀ e ∈ H, e.v4 ≠ z4 → e.v3 ≠ b3 →
      isQ32 a1 b1 b2 a3 e ∨ isQ21 b1 a2 a3 b3 e := by
    intro e he hne hne3b
    have hA := (hHit e he).1
    have hB := (hHit e he).2
    have hi1 : e.v1 = a1 ∨ e.v2 = b2 ∨ e.v3 = p1.v3 := by
      rcases hInt e he p1 hp1 with h | h | h | h
      · exact Or.inl (h.trans hP1.1)
      · exact Or.inr (Or.inl (h.trans hP1.2.1))
      · exact Or.inr (Or.inr h)
      · exact (hne h).elim
    have hi2 : e.v1 = p2.v1 ∨ e.v2 = a2 := by
      rcases hInt e he p2 hp2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (h.trans hP2.1)
      · exact (hne3b (h.trans hP2.2.1)).elim
      · exact (hne (h.trans hz2)).elim
    rcases hi1 with hv1 | hv2 | hv3
    · -- e.v1 = a1
      rcases hi2 with h21 | h22
      · exact (hP2.2.2.1 (h21.symm.trans hv1)).elim
      · -- e.v1 = a1, e.v2 = a2, e.v3 ≠ b3 => misses B!
        rcases hB with h | h | h
        · exact (h1 (hv1.symm.trans h)).elim
        · exact (h2 (h22.symm.trans h)).elim
        · exact (hne3b h).elim
    · -- e.v2 = b2
      rcases hi2 with h21 | h22
      · -- e.v1 = p2.v1 (∉ {a1, b1}), e.v2 = b2; hits A => e.v3 = a3 => Q32!
        have he3 : e.v3 = a3 := by
          rcases hA with h | h | h
          · exact (hP2.2.2.1 (h21.symm.trans h)).elim
          · exact (h2 (h.symm.trans hv2)).elim
          · exact h
        exact Or.inl ⟨hv2, he3, fun hc => hP2.2.2.1 (h21.symm.trans hc),
          fun hc => hP2.2.2.2 (h21.symm.trans hc)⟩
      · exact (h2 (h22.symm.trans hv2)).elim
    · -- e.v3 = p1.v3 (∉ {a3, b3})
      have hne3a : e.v3 ≠ a3 := fun h => hP1.2.2.1 (hv3.symm.trans h)
      rcases hi2 with h21 | h22
      · have h2a : e.v2 = a2 := by
          rcases hA with h | h | h
          · exact (hP2.2.2.1 (h21.symm.trans h)).elim
          · exact h
          · exact (hne3a h).elim
        have h2b : e.v2 = b2 := by
          rcases hB with h | h | h
          · exact (hP2.2.2.2 (h21.symm.trans h)).elim
          · exact h
          · exact (hne3b h).elim
        exact (h2 (h2a.symm.trans h2b)).elim
      · have he1 : e.v1 = b1 := by
          rcases hB with h | h | h
          · exact h
          · exact (h2 (h22.symm.trans h)).elim
          · exact (hne3b h).elim
        exact Or.inr ⟨he1, h22, hne3a, hne3b⟩
  -- Check if Q32 has an edge missing z4
  by_cases hq2_ex : ∃ q2 ∈ H, isQ32 a1 b1 b2 a3 q2 ∧ q2.v4 ≠ z4
  · rcases hq2_ex with ⟨q2, hq2, hQ2, hq2_nez⟩
    let w4 := q2.v4
    have hq3_w : q3.v4 = w4 := by
      rcases hInt q3 hq3 q2 hq2 with h | h | h | h
      · exact (hQ2.2.2.1 (h.symm.trans hQ3.1)).elim
      · exact (hQ3.2.2.2 (h.trans hQ2.1)).elim
      · exact (h3 (hQ2.2.1.symm.trans (h.symm.trans hQ3.2.1))).elim
      · exact h
    by_cases hq1_ex : ∃ q1 ∈ H, isQ21 b1 a2 a3 b3 q1
    · rcases hq1_ex with ⟨q1, hq1, hQ1⟩
      have hq1_w : q1.v4 = w4 := by
        rcases hInt q1 hq1 q3 hq3 with h | h | h | h
        · exact (h1 (hQ3.1.symm.trans (h.symm.trans hQ1.1))).elim
        · exact (hQ3.2.2.1 (h.symm.trans hQ1.2.1)).elim
        · exact (hQ1.2.2.2 (h.trans hQ3.2.1)).elim
        · exact h.trans hq3_w
      -- {z4, w4} covers H!
      refine tau4_le_two_of_cover (C := ⟨∅, ∅, ∅, {z4, w4}⟩) ?_ ?_
      · intro e he
        by_cases hz : e.v4 = z4
        · exact Or.inr (Or.inr (Or.inr (by simp [hz])))
        · right; right; right
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          by_cases h3b : e.v3 = b3
          · -- e.v3 = b3, e.v4 ≠ z4: hits p1 => e.v1 = a1 ∨ e.v2 = b2; hits q1 and q2!
            have hi1 : e.v1 = a1 ∨ e.v2 = b2 := by
              rcases hInt e he p1 hp1 with h | h | h | h
              · exact Or.inl (h.trans hP1.1)
              · exact Or.inr (h.trans hP1.2.1)
              · exact (hP1.2.2.2 (h.symm.trans h3b)).elim
              · exact (hz h).elim
            rcases hi1 with hv1 | hv2
            · -- e.v1 = a1, e.v3 = b3
              by_cases hv2 : e.v2 = b2
              · -- (a1, b2, b3): misses q1 on coords 1,2,3!
                rcases hInt e he q1 hq1 with h | h | h | h
                · exact (h1 (hv1.symm.trans (h.trans hQ1.1))).elim
                · exact (h2 (hQ1.2.1.symm.trans (h.symm.trans hv2))).elim
                · exact (hQ1.2.2.2 (h.symm.trans h3b)).elim
                · exact h.trans hq1_w
              · -- e.v1 = a1, e.v2 ≠ b2, e.v3 = b3: misses q2 on coords 1,2,3!
                rcases hInt e he q2 hq2 with h | h | h | h
                · exact (hQ2.2.2.1 (h.symm.trans hv1)).elim
                · exact (hv2 (h.trans hQ2.1)).elim
                · exact (h3 (hQ2.2.1.symm.trans (h.symm.trans h3b))).elim
                · exact h
            · -- e.v2 = b2, e.v3 = b3; hits A => e.v1 = a1; misses q1 on coords 1,2,3!
              have hv1 : e.v1 = a1 := by
                rcases (hHit e he).1 with h | h | h
                · exact h
                · exact (h2 (h.symm.trans hv2)).elim
                · exact (h3 (h.symm.trans h3b)).elim
              rcases hInt e he q1 hq1 with h | h | h | h
              · exact (h1 (hv1.symm.trans (h.trans hQ1.1))).elim
              · exact (h2 (hQ1.2.1.symm.trans (h.symm.trans hv2))).elim
              · exact (hQ1.2.2.2 (h.symm.trans h3b)).elim
              · exact h.trans hq1_w
          · rcases hmiss_zb e he hz h3b with h | h
            · rcases hInt e he q3 hq3 with hh | hh | hh | hh
              · exact (h.2.2.1 (hh.trans hQ3.1)).elim
              · exact (hQ3.2.2.2 (hh.symm.trans h.1)).elim
              · exact (h3 (h.2.1.symm.trans (hh.trans hQ3.2.1))).elim
              · exact hh.trans hq3_w
            · rcases hInt e he q3 hq3 with hh | hh | hh | hh
              · exact (h1 (hQ3.1.symm.trans (hh.symm.trans h.1))).elim
              · exact (hQ3.2.2.1 (hh.symm.trans h.2.1)).elim
              · exact (h.2.2.2 (hh.trans hQ3.2.1)).elim
              · exact hh.trans hq3_w
      · simp only [Cover4.card, Finset.card_empty, zero_add]
        exact Finset.card_le_two
    · -- Q21 = ∅ and P31 = ∅ => {b2, b3} covers H!
      refine tau4_le_two_of_cover (C := ⟨∅, {b2}, {b3}, ∅⟩) ?_ (by simp [Cover4.card])
      intro e he
      by_cases h2b : e.v2 = b2
      · exact Or.inr (Or.inl (Finset.mem_singleton.mpr h2b))
      · by_cases h3b : e.v3 = b3
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr h3b)))
        · -- e misses b2 and b3 => hits B at b1!
          have hv1 : e.v1 = b1 := by
            rcases (hHit e he).2 with h | h | h
            · exact h
            · exact (h2b h).elim
            · exact (h3b h).elim
          by_cases h2a : e.v2 = a2
          · by_cases h3a : e.v3 = a3
            · -- e = (b1, a2, a3, *): misses p1 on coords 1,2,3 => v4 = z4, AND misses q3 => v4 = w4!
              have hz : e.v4 = z4 := by
                rcases hInt e he p1 hp1 with h | h | h | h
                · exact (h1 (hP1.1.symm.trans (h.symm.trans hv1))).elim
                · exact (h2 (h2a.symm.trans (h.trans hP1.2.1))).elim
                · exact (hP1.2.2.1 (h.symm.trans h3a)).elim
                · exact h
              have hw : e.v4 = w4 := by
                rcases hInt e he q3 hq3 with h | h | h | h
                · exact (h1 (hQ3.1.symm.trans (h.symm.trans hv1))).elim
                · exact (hQ3.2.2.1 (h.symm.trans h2a)).elim
                · exact (h3 (h3a.symm.trans (h.trans hQ3.2.1))).elim
                · exact h.trans hq3_w
              exact (hq2_nez (hw.symm.trans hz)).elim
            · exact (hq1_ex ⟨e, he, hv1, h2a, h3a, h3b⟩).elim
          · -- e.v1 = b1, e.v2 ≠ a2, e.v2 ≠ b2; hits A => e.v3 = a3 => P31!
            have h3a : e.v3 = a3 := by
              rcases (hHit e he).1 with h | h | h
              · exact (h1 (h.symm.trans hv1)).elim
              · exact (h2a h).elim
              · exact h
            exact (hP3_ex ⟨e, he, hv1, h3a, h2a, h2b⟩).elim
  · -- No Q32 edge misses z4
    by_cases hq1_ex : ∃ q1 ∈ H, isQ21 b1 a2 a3 b3 q1 ∧ q1.v4 ≠ z4
    · rcases hq1_ex with ⟨q1, hq1, hQ1, hq1_nez⟩
      let w4 := q1.v4
      have hq3_w : q3.v4 = w4 := by
        rcases hInt q3 hq3 q1 hq1 with h | h | h | h
        · exact (h1 (hQ3.1.symm.trans (h.trans hQ1.1))).elim
        · exact (hQ3.2.2.1 (h.trans hQ1.2.1)).elim
        · exact (hQ1.2.2.2 (h.symm.trans hQ3.2.1)).elim
        · exact h
      -- {a1, a2} covers H!
      refine tau4_le_two_of_cover (C := ⟨{a1}, {a2}, ∅, ∅⟩) ?_ (by simp [Cover4.card])
      intro e he
      by_cases h1a : e.v1 = a1
      · exact Or.inl (Finset.mem_singleton.mpr h1a)
      · by_cases h2a : e.v2 = a2
        · exact Or.inr (Or.inl (Finset.mem_singleton.mpr h2a))
        · -- e misses a1 and a2 => hits A at a3!
          have hv3 : e.v3 = a3 := by
            rcases (hHit e he).1 with h | h | h
            · exact (h1a h).elim
            · exact (h2a h).elim
            · exact h
          by_cases h1b : e.v1 = b1
          · by_cases h2b : e.v2 = b2
            · -- e = (b1, b2, a3, *): misses p2 on coords 1,2,3 => v4 = z4, AND misses q3 => v4 = w4!
              have hz : e.v4 = z4 := by
                rcases hInt e he p2 hp2 with h | h | h | h
                · exact (hP2.2.2.2 (h.symm.trans h1b)).elim
                · exact (h2 (hP2.1.symm.trans (h.symm.trans h2b))).elim
                · exact (h3 (hv3.symm.trans (h.trans hP2.2.1))).elim
                · exact h.trans hz2
              have hw : e.v4 = w4 := by
                rcases hInt e he q3 hq3 with h | h | h | h
                · exact (h1 (hQ3.1.symm.trans (h.symm.trans h1b))).elim
                · exact (hQ3.2.2.2 (h.symm.trans h2b)).elim
                · exact (h3 (hv3.symm.trans (h.trans hQ3.2.1))).elim
                · exact h.trans hq3_w
              exact (hq1_nez (hw.symm.trans hz)).elim
            · exact (hP3_ex ⟨e, he, h1b, hv3, h2a, h2b⟩).elim
          · -- e.v1 ≠ a1, e.v1 ≠ b1, e.v3 = a3; hits B => e.v2 = b2 => Q32!
            have h2b : e.v2 = b2 := by
              rcases (hHit e he).2 with h | h | h
              · exact (h1b h).elim
              · exact h
              · exact (h3 (hv3.symm.trans h)).elim
            -- e ∈ Q32, misses q3 on coords 1,2,3 => e.v4 = w4 ≠ z4, contradicting hq2_ex!
            have hw : e.v4 = w4 := by
              rcases hInt e he q3 hq3 with h | h | h | h
              · exact (h1a (h.trans hQ3.1)).elim
              · exact (hQ3.2.2.2 (h.symm.trans h2b)).elim
              · exact (h3 (hv3.symm.trans (h.trans hQ3.2.1))).elim
              · exact h.trans hq3_w
            exact (hq2_ex ⟨e, he, ⟨h2b, hv3, h1a, h1b⟩, hw.symm ▸ hq1_nez⟩).elim
    · -- Neither Q32 nor Q21 has an edge missing z4 => {b3, z4} covers H!
      refine tau4_le_two_of_cover (C := ⟨∅, ∅, {b3}, {z4}⟩) ?_ (by simp [Cover4.card])
      intro e he
      by_cases hz : e.v4 = z4
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mpr hz)))
      · by_cases h3b : e.v3 = b3
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mpr h3b)))
        · rcases hmiss_zb e he hz h3b with h | h
          · exact (hq2_ex ⟨e, he, h, hz⟩).elim
          · exact (hq1_ex ⟨e, he, h, hz⟩).elim

/-- Cyclic rotation of the first three parts preserves `tau4`. -/
private def rotEdge (e : Edge4 α β γ δ) : Edge4 β γ α δ :=
  ⟨e.v2, e.v3, e.v1, e.v4⟩

private lemma tau4_le_of_rot {H : HGraph4 α β γ δ} {k : ℕ}
    (h : tau4 (H.image rotEdge) ≤ k) : tau4 H ≤ k := by
  obtain ⟨C, hC_cov, hC_card⟩ := exists_min_cover4 (H.image rotEdge)
  let C' : Cover4 α β γ δ := ⟨C.c3, C.c1, C.c2, C.c4⟩
  have hcov : C'.Covers H := by
    intro e he
    have := hC_cov (rotEdge e) (Finset.mem_image_of_mem rotEdge he)
    simp only [rotEdge] at this
    rcases this with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inl h3
    · exact Or.inr (Or.inr (Or.inr h4))
  have hcard : C'.card = C.card := by simp [C', Cover4.card]; omega
  exact le_trans (tau4_le_of_cover hcov) (by omega)

private lemma isIntersecting4_rot {H : HGraph4 α β γ δ} (hInt : IsIntersecting4 H) :
    IsIntersecting4 (H.image rotEdge) := by
  intro e he f hf
  rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
  rcases Finset.mem_image.mp hf with ⟨f', hf', rfl⟩
  rcases hInt e' he' f' hf' with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
private lemma hitsTriple_rot {a1 : α} {a2 : β} {a3 : γ} {e : Edge4 α β γ δ}
    (h : HitsTriple a1 a2 a3 e) : HitsTriple a2 a3 a1 (rotEdge e) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **Two-Disjoint-Triples Lemma (Lemma 3):**
    If `H` is a finite intersecting 4-partite 4-uniform hypergraph in which every edge hits
    both of two disjoint triples `A = (a₁, a₂, a₃)` and `B = (b₁, b₂, b₃)`, then `τ(H) ≤ 2`. -/
theorem two_disjoint_triples
    {H : HGraph4 α β γ δ} {a1 b1 : α} {a2 b2 : β} {a3 b3 : γ}
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3)
    (hInt : IsIntersecting4 H)
    (hHit : ∀ e ∈ H, HitsTriple a1 a2 a3 e ∧ HitsTriple b1 b2 b3 e) :
    tau4 H ≤ 2 := by
  -- Check the three same-coordinate 2-covers first
  by_cases hc1 : (⟨{a1, b1}, ∅, ∅, ∅⟩ : Cover4 α β γ δ).Covers H
  · exact tau4_le_two_of_cover hc1 (by simp only [Cover4.card, Finset.card_empty, add_zero]; exact Finset.card_le_two)
  by_cases hc2 : (⟨∅, {a2, b2}, ∅, ∅⟩ : Cover4 α β γ δ).Covers H
  · exact tau4_le_two_of_cover hc2 (by simp only [Cover4.card, Finset.card_empty, zero_add, add_zero]; exact Finset.card_le_two)
  by_cases hc3 : (⟨∅, ∅, {a3, b3}, ∅⟩ : Cover4 α β γ δ).Covers H
  · exact tau4_le_two_of_cover hc3 (by simp only [Cover4.card, Finset.card_empty, zero_add, add_zero]; exact Finset.card_le_two)
  -- Extract witnesses e1 (misses a1,b1), e2 (misses a2,b2), e3 (misses a3,b3)
  have he1 : ∃ e1 ∈ H, isP23 a1 b1 a2 b3 e1 ∨ isQ32 a1 b1 b2 a3 e1 := by
    simp only [Cover4.Covers, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      or_false, not_forall, not_or] at hc1
    rcases hc1 with ⟨e, he, hne1a, hne1b⟩
    have hA := (hHit e he).1
    have hB := (hHit e he).2
    rcases hA with ha | ha | ha
    · exact (hne1a ha).elim
    · rcases hB with hb | hb | hb
      · exact (hne1b hb).elim
      · exact (h2 (ha.symm.trans hb)).elim
      · exact ⟨e, he, Or.inl ⟨ha, hb, hne1a, hne1b⟩⟩
    · rcases hB with hb | hb | hb
      · exact (hne1b hb).elim
      · exact ⟨e, he, Or.inr ⟨hb, ha, hne1a, hne1b⟩⟩
      · exact (h3 (ha.symm.trans hb)).elim
  have he2 : ∃ e2 ∈ H, isP31 b1 a2 b2 a3 e2 ∨ isQ13 a1 a2 b2 b3 e2 := by
    simp only [Cover4.Covers, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      false_or, or_false, not_forall, not_or] at hc2
    rcases hc2 with ⟨e, he, hne2a, hne2b⟩
    have hA := (hHit e he).1
    have hB := (hHit e he).2
    rcases hA with ha | ha | ha
    · rcases hB with hb | hb | hb
      · exact (h1 (ha.symm.trans hb)).elim
      · exact (hne2b hb).elim
      · exact ⟨e, he, Or.inr ⟨ha, hb, hne2a, hne2b⟩⟩
    · exact (hne2a ha).elim
    · rcases hB with hb | hb | hb
      · exact ⟨e, he, Or.inl ⟨hb, ha, hne2a, hne2b⟩⟩
      · exact (hne2b hb).elim
      · exact (h3 (ha.symm.trans hb)).elim
  have he3 : ∃ e3 ∈ H, isP12 a1 b2 a3 b3 e3 ∨ isQ21 b1 a2 a3 b3 e3 := by
    simp only [Cover4.Covers, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      false_or, or_false, not_forall, not_or] at hc3
    rcases hc3 with ⟨e, he, hne3a, hne3b⟩
    have hA := (hHit e he).1
    have hB := (hHit e he).2
    rcases hA with ha | ha | ha
    · rcases hB with hb | hb | hb
      · exact (h1 (ha.symm.trans hb)).elim
      · exact ⟨e, he, Or.inl ⟨ha, hb, hne3a, hne3b⟩⟩
      · exact (hne3b hb).elim
    · rcases hB with hb | hb | hb
      · exact ⟨e, he, Or.inr ⟨hb, ha, hne3a, hne3b⟩⟩
      · exact (h2 (ha.symm.trans hb)).elim
      · exact (hne3b hb).elim
    · exact (hne3a ha).elim
  rcases he1 with ⟨e1, he1H, h1P | h1Q⟩ <;>
  rcases he2 with ⟨e2, he2H, h2P | h2Q⟩ <;>
  rcases he3 with ⟨e3, he3H, h3P | h3Q⟩
  · -- P23, P31, P12
    exact two_disjoint_triples_3P h1 h2 h3 hInt hHit he3H h3P he1H h1P he2H h2P
  · -- P23, P31, Q21 -> rotate once: (P12, P23, Q13)
    apply tau4_le_of_rot
    refine two_disjoint_triples_2P1Q h2 h3 h1 (isIntersecting4_rot hInt) ?_
      (Finset.mem_image_of_mem rotEdge he1H) ?_
      (Finset.mem_image_of_mem rotEdge he2H) ?_
      (Finset.mem_image_of_mem rotEdge he3H) ?_
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact ⟨hitsTriple_rot (hHit e' he').1, hitsTriple_rot (hHit e' he').2⟩
    · exact ⟨h1P.1, h1P.2.1, h1P.2.2.1, h1P.2.2.2⟩
    · exact ⟨h2P.2.1, h2P.1, h2P.2.2.1, h2P.2.2.2⟩
    · exact ⟨h3Q.2.1, h3Q.1, h3Q.2.2.1, h3Q.2.2.2⟩
  · -- P23, Q13, P12
    exact two_disjoint_triples_2P1Q h1 h2 h3 hInt hHit he3H h3P he1H h1P he2H h2Q
  · -- P23, Q13, Q21 -> swap A<->B, then rotate once!
    -- After swap A<->B: P23->Q32, Q13->P31, Q21->P12; rotate twice (= rot of rot): (P23, P31, Q13) -> wait:
    -- Even simpler: after swap A<->B, e2 ∈ P31', e3 ∈ P12', e1 ∈ Q32'.
    -- Rotate twice (coords 3,1,2): P31' -> P12'', P12' -> P23'', Q32' -> Q13''!
    apply tau4_le_of_rot
    apply tau4_le_of_rot
    have hHitBA : ∀ e ∈ H, HitsTriple b1 b2 b3 e ∧ HitsTriple a1 a2 a3 e :=
      fun e he => ⟨(hHit e he).2, (hHit e he).1⟩
    refine two_disjoint_triples_2P1Q h3.symm h1.symm h2.symm
      (isIntersecting4_rot (isIntersecting4_rot hInt)) ?_
      (Finset.mem_image_of_mem rotEdge (Finset.mem_image_of_mem rotEdge he2H)) ?_
      (Finset.mem_image_of_mem rotEdge (Finset.mem_image_of_mem rotEdge he3H)) ?_
      (Finset.mem_image_of_mem rotEdge (Finset.mem_image_of_mem rotEdge he1H)) ?_
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e1', he1', rfl⟩
      rcases Finset.mem_image.mp he1' with ⟨e', he', rfl⟩
      exact ⟨hitsTriple_rot (hitsTriple_rot (hHitBA e' he').1),
        hitsTriple_rot (hitsTriple_rot (hHitBA e' he').2)⟩
    · exact ⟨h2Q.2.1, h2Q.1, h2Q.2.2.2, h2Q.2.2.1⟩
    · exact ⟨h3Q.1, h3Q.2.1, h3Q.2.2.2, h3Q.2.2.1⟩
    · exact ⟨h1P.2.1, h1P.1, h1P.2.2.2, h1P.2.2.1⟩
  · -- Q32, P31, P12 -> rotate twice: P31->P12', P12->P23', Q32->Q13'!
    apply tau4_le_of_rot
    apply tau4_le_of_rot
    refine two_disjoint_triples_2P1Q h3 h1 h2
      (isIntersecting4_rot (isIntersecting4_rot hInt)) ?_
      (Finset.mem_image_of_mem rotEdge (Finset.mem_image_of_mem rotEdge he2H)) ?_
      (Finset.mem_image_of_mem rotEdge (Finset.mem_image_of_mem rotEdge he3H)) ?_
      (Finset.mem_image_of_mem rotEdge (Finset.mem_image_of_mem rotEdge he1H)) ?_
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e1', he1', rfl⟩
      rcases Finset.mem_image.mp he1' with ⟨e', he', rfl⟩
      exact ⟨hitsTriple_rot (hitsTriple_rot (hHit e' he').1),
        hitsTriple_rot (hitsTriple_rot (hHit e' he').2)⟩
    · exact ⟨h2P.2.1, h2P.1, h2P.2.2.1, h2P.2.2.2⟩
    · exact ⟨h3P.1, h3P.2.1, h3P.2.2.1, h3P.2.2.2⟩
    · exact ⟨h1Q.2.1, h1Q.1, h1Q.2.2.1, h1Q.2.2.2⟩
  · -- Q32, P31, Q21 -> swap A<->B: P23', Q13', P12'!
    have hHitBA : ∀ e ∈ H, HitsTriple b1 b2 b3 e ∧ HitsTriple a1 a2 a3 e :=
      fun e he => ⟨(hHit e he).2, (hHit e he).1⟩
    exact two_disjoint_triples_2P1Q h1.symm h2.symm h3.symm hInt hHitBA
      he3H ⟨h3Q.1, h3Q.2.1, h3Q.2.2.2, h3Q.2.2.1⟩
      he1H ⟨h1Q.1, h1Q.2.1, h1Q.2.2.2, h1Q.2.2.1⟩
      he2H ⟨h2P.1, h2P.2.1, h2P.2.2.2, h2P.2.2.1⟩
  · -- Q32, Q13, P12 -> swap A<->B then rotate once: P23', P31', Q21' -> P12'', P23'', Q13''!
    apply tau4_le_of_rot
    have hHitBA : ∀ e ∈ H, HitsTriple b1 b2 b3 e ∧ HitsTriple a1 a2 a3 e :=
      fun e he => ⟨(hHit e he).2, (hHit e he).1⟩
    refine two_disjoint_triples_2P1Q h2.symm h3.symm h1.symm (isIntersecting4_rot hInt) ?_
      (Finset.mem_image_of_mem rotEdge he1H) ?_
      (Finset.mem_image_of_mem rotEdge he2H) ?_
      (Finset.mem_image_of_mem rotEdge he3H) ?_
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact ⟨hitsTriple_rot (hHitBA e' he').1, hitsTriple_rot (hHitBA e' he').2⟩
    · exact ⟨h1Q.1, h1Q.2.1, h1Q.2.2.2, h1Q.2.2.1⟩
    · exact ⟨h2Q.2.1, h2Q.1, h2Q.2.2.2, h2Q.2.2.1⟩
    · exact ⟨h3P.2.1, h3P.1, h3P.2.2.2, h3P.2.2.1⟩
  · -- Q32, Q13, Q21 -> swap A<->B: P23', P31', P12'!
    have hHitBA : ∀ e ∈ H, HitsTriple b1 b2 b3 e ∧ HitsTriple a1 a2 a3 e :=
      fun e he => ⟨(hHit e he).2, (hHit e he).1⟩
    exact two_disjoint_triples_3P h1.symm h2.symm h3.symm hInt hHitBA
      he3H ⟨h3Q.1, h3Q.2.1, h3Q.2.2.2, h3Q.2.2.1⟩
      he1H ⟨h1Q.1, h1Q.2.1, h1Q.2.2.2, h1Q.2.2.1⟩
      he2H ⟨h2Q.1, h2Q.2.1, h2Q.2.2.2, h2Q.2.2.1⟩

/-- **Gyárfás's `(4,1)` Theorem (Corollary of Lemma 3):**
    Every finite intersecting 4-partite 4-uniform hypergraph has `τ(H) ≤ 3`. -/
theorem gyarfas_4_1 {H : HGraph4 α β γ δ} (hnu : nu4 H ≤ 1) : tau4 H ≤ 3 := by
  have hInt : IsIntersecting4 H := isIntersecting4_of_nu4_le_one hnu
  by_cases hempty : H = ∅
  · rw [hempty, tau4_empty]; omega
  obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  let C0 : Cover4 α β γ δ := ⟨{e0.v1}, {e0.v2}, {e0.v3}, ∅⟩
  by_cases hcov0 : C0.Covers H
  · exact le_trans (tau4_le_of_cover hcov0) (by simp [C0, Cover4.card])
  -- Otherwise there is e1 ∈ H disjoint from e0 on parts 1, 2, 3 (so e1.v4 = e0.v4)
  simp only [C0, Cover4.Covers, Finset.mem_singleton, Finset.notMem_empty, or_false,
    not_forall, not_or] at hcov0
  rcases hcov0 with ⟨e1, he1, h1, h2, h3⟩
  have hv4 : e1.v4 = e0.v4 := by
    rcases hInt e1 he1 e0 he0 with h | h | h | h
    · exact (h1 h).elim
    · exact (h2 h).elim
    · exact (h3 h).elim
    · exact h
  let H' : HGraph4 α β γ δ := H.filter (fun e => e.v4 ≠ e0.v4)
  have hInt' : IsIntersecting4 H' := fun e he f hf =>
    hInt e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1
  have hHit' : ∀ e ∈ H', HitsTriple e0.v1 e0.v2 e0.v3 e ∧ HitsTriple e1.v1 e1.v2 e1.v3 e := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, hne4⟩
    constructor
    · rcases hInt e heH e0 he0 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact (hne4 h).elim
    · rcases hInt e heH e1 he1 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact (hne4 (h.trans hv4)).elim
  have htau' : tau4 H' ≤ 2 :=
    two_disjoint_triples (Ne.symm h1) (Ne.symm h2) (Ne.symm h3) hInt' hHit'
  obtain ⟨C', hC'_cov, hC'_card⟩ := exists_min_cover4 H'
  let C : Cover4 α β γ δ := C'.union ⟨∅, ∅, ∅, {e0.v4}⟩
  have hC_cov : C.Covers H := by
    intro e he
    by_cases h4 : e.v4 = e0.v4
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ (Finset.mem_singleton.mpr h4))))
    · have hmem : e ∈ H' := Finset.mem_filter.mpr ⟨he, h4⟩
      rcases hC'_cov e hmem with h | h | h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr (Or.inl (Finset.mem_union_left _ h))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h)))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ h)))
  have hcard : C.card ≤ C'.card + 1 := by
    have hu := Cover4.card_union_le C' ⟨∅, ∅, ∅, {e0.v4}⟩
    have h1 : (⟨∅, ∅, ∅, {e0.v4}⟩ : Cover4 α β γ δ).card = 1 := by simp [Cover4.card]
    dsimp only [C]
    omega
  have hle := tau4_le_of_cover hC_cov
  omega

end TwoDisjointTriples

end Ryser4
