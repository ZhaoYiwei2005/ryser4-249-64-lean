import Ryser4.Rank3
import Ryser4.Residual

/-!
# Main Theorems: Universal Explicit Linear Bound for $r = 4$ Ryser's Conjecture

We prove:
1. **Parametric Master Theorem (`ryser4_parametric_bound`):**
   If every finite 3-partite 3-uniform hypergraph `G` satisfies `q₃ * τ(G) ≤ p₃ * ν(G)`
   with `10 * q₃ ≤ 9 * p₃`, then every finite 4-partite 4-uniform hypergraph `H` satisfies
     `(3 * p₃ + q₃) * τ(H) ≤ (12 * p₃ + 3 * q₃) * ν(H)`.
2. **Main Unconditional Theorem (`ryser4_universal_bound`):**
   Instantiating with our unconditional elementary $r = 3$ bound (`p₃ = 19, q₃ = 7`),
   every finite 4-partite 4-uniform hypergraph `H` satisfies
     `64 * τ(H) ≤ 249 * ν(H)`   (i.e. `τ(H) ≤ (249/64) ν(H) = 3.890625 ν(H)`).
3. **Aharoni-Conditional Corollary (`ryser4_given_aharoni`):**
   Taking Aharoni's $r = 3$ theorem (`τ(G) ≤ 2 * ν(G)`) as an explicit hypothesis parameter
   (no custom axiom), every finite 4-partite 4-uniform hypergraph `H` satisfies
     `7 * τ(H) ≤ 27 * ν(H)`   (i.e. `τ(H) ≤ (27/7) ν(H) ≈ 3.85714 ν(H)`).
-/

namespace Ryser4

section MainBound

variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- A subset `R ⊆ H4` is a valid triple-packing if its edges are pairwise `(v1, v2, v3)`-disjoint
    and each `m ∈ M` receives either 0 or 3 edges of `R` on `m.v4`. -/
private def IsGoodTriplePack (M H4 R : HGraph4 α β γ δ) : Prop :=
  R ⊆ H4 ∧
  (∀ e ∈ R, ∀ f ∈ R, e ≠ f → e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 ∧ e.v3 ≠ f.v3) ∧
  (∀ m ∈ M, (R.filter (fun e => e.v4 = m.v4)).card = 0 ∨
            (R.filter (fun e => e.v4 = m.v4)).card = 3)

private instance (M H4 R : HGraph4 α β γ δ) : Decidable (IsGoodTriplePack M H4 R) :=
  inferInstanceAs (Decidable (R ⊆ H4 ∧
    (∀ e ∈ R, ∀ f ∈ R, e ≠ f → e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 ∧ e.v3 ≠ f.v3) ∧
    (∀ m ∈ M, (R.filter (fun e => e.v4 = m.v4)).card = 0 ∨
              (R.filter (fun e => e.v4 = m.v4)).card = 3)))

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
private lemma isGoodTriplePack_empty (M H4 : HGraph4 α β γ δ) : IsGoodTriplePack M H4 ∅ := by
  refine ⟨Finset.empty_subset _, ?_, ?_⟩
  · intro e he; simp at he
  · intro m _; left; simp

/-- Pigeonhole helper: if `P` is pairwise `(v1, v2, v3)`-disjoint and
    `A1.card + A2.card + A3.card < P.card`, then some edge in `P` misses `A1`, `A2`, and `A3`. -/
private lemma exists_miss_of_pairwise_disj123
    {P : HGraph4 α β γ δ}
    (hP : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 ∧ e.v3 ≠ f.v3)
    {A1 : Finset α} {A2 : Finset β} {A3 : Finset γ}
    (hlt : A1.card + A2.card + A3.card < P.card) :
    ∃ r ∈ P, r.v1 ∉ A1 ∧ r.v2 ∉ A2 ∧ r.v3 ∉ A3 := by
  let P1 := P.filter (fun r => r.v1 ∈ A1)
  let P2 := P.filter (fun r => r.v2 ∈ A2)
  let P3 := P.filter (fun r => r.v3 ∈ A3)
  have hc1 : P1.card ≤ A1.card := by
    have hinj : Set.InjOn Edge4.v1 (P1 : Set (Edge4 α β γ δ)) := by
      intro x hx y hy heq
      by_contra hne
      exact (hP x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne).1 heq
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩; exact (Finset.mem_filter.mp hr).2)
  have hc2 : P2.card ≤ A2.card := by
    have hinj : Set.InjOn Edge4.v2 (P2 : Set (Edge4 α β γ δ)) := by
      intro x hx y hy heq
      by_contra hne
      exact (hP x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne).2.1 heq
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (fun b hb => by
      rcases Finset.mem_image.mp hb with ⟨r, hr, rfl⟩; exact (Finset.mem_filter.mp hr).2)
  have hc3 : P3.card ≤ A3.card := by
    have hinj : Set.InjOn Edge4.v3 (P3 : Set (Edge4 α β γ δ)) := by
      intro x hx y hy heq
      by_contra hne
      exact (hP x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne).2.2 heq
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (fun c hc => by
      rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩; exact (Finset.mem_filter.mp hr).2)
  have hu : (P1 ∪ P2 ∪ P3).card < P.card := by
    have h1 := Finset.card_union_le (P1 ∪ P2) P3
    have h2 := Finset.card_union_le P1 P2
    omega
  have hne : (P \ (P1 ∪ P2 ∪ P3)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : P ⊆ P1 ∪ P2 ∪ P3 := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨r, hr⟩ := hne
  rcases Finset.mem_sdiff.mp hr with ⟨hrP, hrnot⟩
  simp only [P1, P2, P3, Finset.mem_union, Finset.mem_filter, not_or] at hrnot
  exact ⟨r, hrP, fun h => hrnot.1.1 ⟨hrP, h⟩, fun h => hrnot.1.2 ⟨hrP, h⟩, fun h => hrnot.2 ⟨hrP, h⟩⟩

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
private lemma hits_three_disj_triples
    {t1 t2 t3 f : Edge4 α β γ δ}
    (hd12 : t1.v1 ≠ t2.v1 ∧ t1.v2 ≠ t2.v2 ∧ t1.v3 ≠ t2.v3)
    (hd13 : t1.v1 ≠ t3.v1 ∧ t1.v2 ≠ t3.v2 ∧ t1.v3 ≠ t3.v3)
    (hd23 : t2.v1 ≠ t3.v1 ∧ t2.v2 ≠ t3.v2 ∧ t2.v3 ≠ t3.v3)
    (h1 : HitsTriple t1.v1 t1.v2 t1.v3 f)
    (h2 : HitsTriple t2.v1 t2.v2 t2.v3 f)
    (h3 : HitsTriple t3.v1 t3.v2 t3.v3 f) :
    (f.v1 = t1.v1 ∨ f.v1 = t2.v1 ∨ f.v1 = t3.v1) ∧
    (f.v2 = t1.v2 ∨ f.v2 = t2.v2 ∨ f.v2 = t3.v2) ∧
    (f.v3 = t1.v3 ∨ f.v3 = t2.v3 ∨ f.v3 = t3.v3) := by
  rcases h1 with x1 | x2 | x3 <;> rcases h2 with y1 | y2 | y3 <;> rcases h3 with z1 | z2 | z3
  · exact (hd12.1 (x1.symm.trans y1)).elim
  · exact (hd12.1 (x1.symm.trans y1)).elim
  · exact (hd12.1 (x1.symm.trans y1)).elim
  · exact (hd13.1 (x1.symm.trans z1)).elim
  · exact (hd23.2.1 (y2.symm.trans z2)).elim
  · exact ⟨Or.inl x1, Or.inr (Or.inl y2), Or.inr (Or.inr z3)⟩
  · exact (hd13.1 (x1.symm.trans z1)).elim
  · exact ⟨Or.inl x1, Or.inr (Or.inr z2), Or.inr (Or.inl y3)⟩
  · exact (hd23.2.2 (y3.symm.trans z3)).elim
  · exact (hd23.1 (y1.symm.trans z1)).elim
  · exact (hd13.2.1 (x2.symm.trans z2)).elim
  · exact ⟨Or.inr (Or.inl y1), Or.inl x2, Or.inr (Or.inr z3)⟩
  · exact (hd12.2.1 (x2.symm.trans y2)).elim
  · exact (hd12.2.1 (x2.symm.trans y2)).elim
  · exact (hd12.2.1 (x2.symm.trans y2)).elim
  · exact ⟨Or.inr (Or.inr z1), Or.inl x2, Or.inr (Or.inl y3)⟩
  · exact (hd13.2.1 (x2.symm.trans z2)).elim
  · exact (hd23.2.2 (y3.symm.trans z3)).elim
  · exact (hd23.1 (y1.symm.trans z1)).elim
  · exact ⟨Or.inr (Or.inl y1), Or.inr (Or.inr z2), Or.inl x3⟩
  · exact (hd13.2.2 (x3.symm.trans z3)).elim
  · exact ⟨Or.inr (Or.inr z1), Or.inr (Or.inl y2), Or.inl x3⟩
  · exact (hd23.2.1 (y2.symm.trans z2)).elim
  · exact (hd13.2.2 (x3.symm.trans z3)).elim
  · exact (hd12.2.2 (x3.symm.trans y3)).elim
  · exact (hd12.2.2 (x3.symm.trans y3)).elim
  · exact (hd12.2.2 (x3.symm.trans y3)).elim

/-- **Parametric Master Theorem (Theorem 6):**
    Given any universal $r = 3$ linear bound `q3 * τ(G) ≤ p3 * ν(G)` with `10 * q3 ≤ 9 * p3`,
    every finite 4-partite 4-uniform hypergraph `H` satisfies
    `(3 * p3 + q3) * τ(H) ≤ (12 * p3 + 3 * q3) * ν(H)`. -/
theorem ryser4_parametric_bound
    {p3 q3 : ℕ} (hq : 10 * q3 ≤ 9 * p3)
    (hRank3 : ∀ G : HGraph3 α β γ, q3 * tau3 G ≤ p3 * nu3 G)
    (H : HGraph4 α β γ δ) :
    (3 * p3 + q3) * tau4 H ≤ (12 * p3 + 3 * q3) * nu4 H := by
  classical
  obtain ⟨M, hM_sub, hM_match, hM_card⟩ := exists_max_matching4 H
  let ν := nu4 H
  have hM_v4_inj : ∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁.v4 = m₂.v4 → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    by_contra hne
    exact (hM_match m₁ hm₁ m₂ hm₂ hne).2.2.2 heq
  -- H4: edges of H hitting M only on part 4
  let H4 : HGraph4 α β γ δ :=
    H.filter (fun e => e.v1 ∉ M.image Edge4.v1 ∧ e.v2 ∉ M.image Edge4.v2 ∧
                       e.v3 ∉ M.image Edge4.v3 ∧ e.v4 ∈ M.image Edge4.v4)
  -- Pick a maximum-cardinality valid triple-packing R ⊆ H4
  have hne_pack : (H4.powerset.filter (IsGoodTriplePack M H4)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      isGoodTriplePack_empty M H4⟩⟩
  obtain ⟨R, hR_mem, hR_max⟩ :=
    Finset.exists_mem_eq_sup (H4.powerset.filter (IsGoodTriplePack M H4)) hne_pack Finset.card
  have hR_pack : IsGoodTriplePack M H4 R := (Finset.mem_filter.mp hR_mem).2
  have hR_sub_H4 : R ⊆ H4 := hR_pack.1
  have hR_disj123 : ∀ e ∈ R, ∀ f ∈ R, e ≠ f → e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 ∧ e.v3 ≠ f.v3 := hR_pack.2.1
  have hR_fib : ∀ m ∈ M, (R.filter (fun e => e.v4 = m.v4)).card = 0 ∨
      (R.filter (fun e => e.v4 = m.v4)).card = 3 := hR_pack.2.2
  have hR_opt : ∀ R' : HGraph4 α β γ δ, IsGoodTriplePack M H4 R' → R'.card ≤ R.card := by
    intro R' hR'
    rw [← hR_max]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hR'.1, hR'⟩)
  -- S ⊆ M: edges of M with 3 packed edges in R
  let S : HGraph4 α β γ δ := M.filter (fun m => (R.filter (fun e => e.v4 = m.v4)).card = 3)
  let a3 := S.card
  have hS_sub_M : S ⊆ M := Finset.filter_subset _ _
  -- R.card = 3 * a3
  have hR_card : R.card = 3 * a3 := by
    have hR_eq : R = S.biUnion (fun m => R.filter (fun e => e.v4 = m.v4)) := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, S]
      constructor
      · intro heR
        have hv4 : e.v4 ∈ M.image Edge4.v4 := (Finset.mem_filter.mp (hR_sub_H4 heR)).2.2.2.2
        rcases Finset.mem_image.mp hv4 with ⟨m, hmM, hmv4⟩
        refine ⟨m, ⟨hmM, ?_⟩, heR, hmv4.symm⟩
        rcases hR_fib m hmM with h0 | h3
        · have hpos : 0 < (R.filter (fun x => x.v4 = m.v4)).card :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heR, hmv4.symm⟩⟩
          omega
        · exact h3
      · rintro ⟨_, _, heR, _⟩; exact heR
    have hdisj : Set.PairwiseDisjoint (S : Set (Edge4 α β γ δ))
        (fun m => R.filter (fun e => e.v4 = m.v4)) := by
      intro m₁ hm₁ m₂ hm₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact hne (hM_v4_inj m₁ (Finset.mem_filter.mp hm₁).1 m₂ (Finset.mem_filter.mp hm₂).1
        ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2))
    conv_lhs => rw [hR_eq]
    rw [Finset.card_biUnion hdisj]
    calc ∑ m ∈ S, (R.filter (fun e => e.v4 = m.v4)).card
        = ∑ _m ∈ S, 3 := Finset.sum_congr rfl (fun m hm => (Finset.mem_filter.mp hm).2)
      _ = S.card * 3 := by simp
      _ = 3 * a3 := by dsimp only [a3]; omega
  -- Remaining edges of H4 disjoint from S on v4 and from R on v1, v2, v3
  let H4_rem : HGraph4 α β γ δ :=
    H4.filter (fun e => e.v4 ∉ S.image Edge4.v4 ∧ e.v1 ∉ R.image Edge4.v1 ∧
                        e.v2 ∉ R.image Edge4.v2 ∧ e.v3 ∉ R.image Edge4.v3)
  -- Key maximality property: no m ∈ M \ S has 3 pairwise-(v1,v2,v3)-disjoint edges in H4_rem!
  have hrem_deg_le_two : ∀ m₀ ∈ M \ S, ∀ T : HGraph4 α β γ δ,
      T ⊆ H4_rem → (∀ e ∈ T, e.v4 = m₀.v4) →
      (∀ e ∈ T, ∀ f ∈ T, e ≠ f → e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 ∧ e.v3 ≠ f.v3) →
      T.card ≤ 2 := by
    intro m₀ hm₀ T hT_sub hT_v4 hT_disj
    by_contra hge
    push Not at hge
    obtain ⟨T3, hT3_sub, hT3_card⟩ := Finset.exists_subset_card_eq hge
    have hm₀M : m₀ ∈ M := (Finset.mem_sdiff.mp hm₀).1
    have hm₀_notS : m₀ ∉ S := (Finset.mem_sdiff.mp hm₀).2
    have hfib0 : (R.filter (fun e => e.v4 = m₀.v4)).card = 0 := by
      rcases hR_fib m₀ hm₀M with h0 | h3
      · exact h0
      · exact (hm₀_notS (Finset.mem_filter.mpr ⟨hm₀M, h3⟩)).elim
    have hdisjRT : Disjoint R T3 := by
      rw [Finset.disjoint_left]
      intro e heR heT
      exact (Finset.mem_filter.mp (hT_sub (hT3_sub heT))).2.2.1 (Finset.mem_image_of_mem Edge4.v1 heR)
    let R' := R ∪ T3
    have hR'_pack : IsGoodTriplePack M H4 R' := by
      refine ⟨?_, ?_, ?_⟩
      · exact Finset.union_subset hR_sub_H4 (fun e he => (Finset.mem_filter.mp (hT_sub (hT3_sub he))).1)
      · intro x hx y hy hxy
        rcases Finset.mem_union.mp hx with hxR | hxT <;> rcases Finset.mem_union.mp hy with hyR | hyT
        · exact hR_disj123 x hxR y hyR hxy
        · have hp := (Finset.mem_filter.mp (hT_sub (hT3_sub hyT))).2.2
          exact ⟨fun h => hp.1 (h.symm ▸ Finset.mem_image_of_mem Edge4.v1 hxR),
                 fun h => hp.2.1 (h.symm ▸ Finset.mem_image_of_mem Edge4.v2 hxR),
                 fun h => hp.2.2 (h.symm ▸ Finset.mem_image_of_mem Edge4.v3 hxR)⟩
        · have hp := (Finset.mem_filter.mp (hT_sub (hT3_sub hxT))).2.2
          exact ⟨fun h => hp.1 (h ▸ Finset.mem_image_of_mem Edge4.v1 hyR),
                 fun h => hp.2.1 (h ▸ Finset.mem_image_of_mem Edge4.v2 hyR),
                 fun h => hp.2.2 (h ▸ Finset.mem_image_of_mem Edge4.v3 hyR)⟩
        · exact hT_disj x (hT3_sub hxT) y (hT3_sub hyT) hxy
      · intro m hmM
        by_cases hm : m = m₀
        · subst hm
          right
          have hfeq : R'.filter (fun e => e.v4 = m.v4) = T3 := by
            ext x
            simp only [R', Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hxR | hxT, hxv4⟩
              · have hpos : 0 < (R.filter (fun e => e.v4 = m.v4)).card :=
                  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxR, hxv4⟩⟩
                omega
              · exact hxT
            · intro hxT
              exact ⟨Or.inr hxT, hT_v4 x (hT3_sub hxT)⟩
          rw [hfeq, hT3_card]
        · have hmv4_ne : m.v4 ≠ m₀.v4 := fun h => hm (hM_v4_inj m hmM m₀ hm₀M h)
          have hfeq : R'.filter (fun e => e.v4 = m.v4) = R.filter (fun e => e.v4 = m.v4) := by
            ext x
            simp only [R', Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hxR | hxT, hxv4⟩
              · exact ⟨hxR, hxv4⟩
              · exact (hmv4_ne (hxv4.symm.trans (hT_v4 x (hT3_sub hxT)))).elim
            · rintro ⟨hxR, hxv4⟩; exact ⟨Or.inl hxR, hxv4⟩
          rw [hfeq]; exact hR_fib m hmM
    have hcard_R' : R'.card = R.card + 3 := by
      dsimp only [R']
      rw [Finset.card_union_of_disjoint hdisjRT, hT3_card]
    have hle := hR_opt R' hR'_pack
    omega
  -- Project H4_rem to 3-partite 3-graph G4 on (v1, v2, v3)
  let G4 : HGraph3 α β γ := H4_rem.image (fun e => Edge3.mk e.v1 e.v2 e.v3)
  obtain ⟨NG, hNG_sub, hNG_match, hNG_card⟩ := exists_max_matching3 G4
  obtain ⟨CG, hCG_cov, hCG_card⟩ := exists_min_cover3 G4
  have hG4_bound : q3 * CG.card ≤ p3 * NG.card := by
    rw [hCG_card, hNG_card]
    exact hRank3 G4
  -- Lift NG to Nstar ⊆ H4_rem
  have hNG_lift_ex : ∀ t ∈ NG, ∃ e ∈ H4_rem, e.v1 = t.v1 ∧ e.v2 = t.v2 ∧ e.v3 = t.v3 := by
    intro t ht
    rcases Finset.mem_image.mp (hNG_sub ht) with ⟨e, he, hteq⟩
    exact ⟨e, he, congrArg Edge3.v1 hteq, congrArg Edge3.v2 hteq, congrArg Edge3.v3 hteq⟩
  let liftA : {t // t ∈ NG} → Edge4 α β γ δ := fun t => Classical.choose (hNG_lift_ex t.1 t.2)
  have hliftA_spec : ∀ t : {t // t ∈ NG},
      liftA t ∈ H4_rem ∧ (liftA t).v1 = t.1.v1 ∧ (liftA t).v2 = t.1.v2 ∧ (liftA t).v3 = t.1.v3 :=
    fun t => Classical.choose_spec (hNG_lift_ex t.1 t.2)
  let Nstar : HGraph4 α β γ δ := NG.attach.image liftA
  have hNstar_sub : Nstar ⊆ H4_rem := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
    exact (hliftA_spec t).1
  have hNstar_disj123 : ∀ e ∈ Nstar, ∀ f ∈ Nstar, e ≠ f → e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 ∧ e.v3 ≠ f.v3 := by
    intro e he f hf hne
    rcases Finset.mem_image.mp he with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hf with ⟨t₂, _, rfl⟩
    have htne : t₁.1 ≠ t₂.1 := fun h => hne (by congr 1; exact Subtype.ext h)
    have hd := hNG_match t₁.1 t₁.2 t₂.1 t₂.2 htne
    rw [(hliftA_spec t₁).2.1, (hliftA_spec t₂).2.1,
        (hliftA_spec t₁).2.2.1, (hliftA_spec t₂).2.2.1,
        (hliftA_spec t₁).2.2.2, (hliftA_spec t₂).2.2.2]
    exact hd
  have hNstar_card : Nstar.card = NG.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro t₁ t₂ h
    apply Subtype.ext
    ext
    · rw [← (hliftA_spec t₁).2.1, ← (hliftA_spec t₂).2.1, h]
    · rw [← (hliftA_spec t₁).2.2.1, ← (hliftA_spec t₂).2.2.1, h]
    · rw [← (hliftA_spec t₁).2.2.2, ← (hliftA_spec t₂).2.2.2, h]
  -- Partition M \ S by degree in Nstar: M0 (deg 0), M1 (deg 1), M2 (deg 2)
  let fib : Edge4 α β γ δ → HGraph4 α β γ δ := fun m => Nstar.filter (fun g => g.v4 = m.v4)
  have hfib_le2 : ∀ m ∈ M \ S, (fib m).card ≤ 2 := by
    intro m hm
    exact hrem_deg_le_two m hm (fib m)
      (fun g hg => hNstar_sub (Finset.mem_filter.mp hg).1)
      (fun g hg => (Finset.mem_filter.mp hg).2)
      (fun e he f hf hne => hNstar_disj123 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hne)
  let M0 : HGraph4 α β γ δ := (M \ S).filter (fun m => (fib m).card = 0)
  let M1 : HGraph4 α β γ δ := (M \ S).filter (fun m => (fib m).card = 1)
  let M2 : HGraph4 α β γ δ := (M \ S).filter (fun m => (fib m).card = 2)
  let a1 := M1.card
  let a2 := M2.card
  have hM012_union : M0 ∪ M1 ∪ M2 = M \ S := by
    ext m
    simp only [M0, M1, M2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hm, _⟩ | ⟨hm, _⟩) | ⟨hm, _⟩) <;> exact hm
    · intro hm
      have hle := hfib_le2 m hm
      by_cases h0 : (fib m).card = 0
      · exact Or.inl (Or.inl ⟨hm, h0⟩)
      · by_cases h1 : (fib m).card = 1
        · exact Or.inl (Or.inr ⟨hm, h1⟩)
        · exact Or.inr ⟨hm, by omega⟩
  have hM0_disj_M1 : Disjoint M0 M1 := by
    rw [Finset.disjoint_left]; intro m h0 h1
    have c0 := (Finset.mem_filter.mp h0).2; have c1 := (Finset.mem_filter.mp h1).2; omega
  have hM01_disj_M2 : Disjoint (M0 ∪ M1) M2 := by
    rw [Finset.disjoint_left]; intro m h01 h2
    have c2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have c0 := (Finset.mem_filter.mp h0).2; omega
    · have c1 := (Finset.mem_filter.mp h1).2; omega
  have hM_part_card : M0.card + a1 + a2 + a3 = ν := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS_sub_M
    have h2 : (M \ S).card = M0.card + M1.card + M2.card := by
      rw [← hM012_union, Finset.card_union_of_disjoint hM01_disj_M2,
          Finset.card_union_of_disjoint hM0_disj_M1]
    dsimp only [a1, a2, a3, ν]; omega
  -- Nstar.card = a1 + 2 * a2
  have hNstar_eq_sum : Nstar.card = a1 + 2 * a2 := by
    have hN_eq : Nstar = (M \ S).biUnion fib := by
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff, fib]
      constructor
      · intro hgN
        have hgrem := hNstar_sub hgN
        have hgH4 := (Finset.mem_filter.mp hgrem).1
        have hgnotS := (Finset.mem_filter.mp hgrem).2.1
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hgH4).2.2.2.2 with ⟨m, hmM, hmv4⟩
        have hmnotS : m ∉ S := fun h => hgnotS (Finset.mem_image.mpr ⟨m, h, hmv4⟩)
        exact ⟨m, ⟨hmM, hmnotS⟩, hgN, hmv4.symm⟩
      · rintro ⟨_, _, hgN, _⟩; exact hgN
    have hdisj : Set.PairwiseDisjoint ((M \ S : HGraph4 α β γ δ) : Set (Edge4 α β γ δ)) fib := by
      intro m₁ hm₁ m₂ hm₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      have hm₁' : m₁ ∈ M \ S := hm₁
      have hm₂' : m₂ ∈ M \ S := hm₂
      exact hne (hM_v4_inj m₁ (Finset.mem_sdiff.mp hm₁').1 m₂ (Finset.mem_sdiff.mp hm₂').1
        ((Finset.mem_filter.mp hg1).2.symm.trans (Finset.mem_filter.mp hg2).2))
    conv_lhs => rw [hN_eq]
    rw [Finset.card_biUnion hdisj, ← hM012_union, Finset.sum_union hM01_disj_M2,
        Finset.sum_union hM0_disj_M1]
    have hs0 : ∑ m ∈ M0, (fib m).card = 0 :=
      Finset.sum_eq_zero (fun m hm => (Finset.mem_filter.mp hm).2)
    have hs1 : ∑ m ∈ M1, (fib m).card = a1 := by
      calc ∑ m ∈ M1, (fib m).card
          = ∑ _m ∈ M1, 1 := Finset.sum_congr rfl (fun m hm => (Finset.mem_filter.mp hm).2)
        _ = a1 := by simp [a1]
    have hs2 : ∑ m ∈ M2, (fib m).card = 2 * a2 := by
      calc ∑ m ∈ M2, (fib m).card
          = ∑ _m ∈ M2, 2 := Finset.sum_congr rfl (fun m hm => (Finset.mem_filter.mp hm).2)
        _ = M2.card * 2 := by simp
        _ = 2 * a2 := by dsimp only [a2]; omega
    omega
  -- =========================================================================
  -- COVER 1: V123(M) ∪ V123(R) ∪ CG ∪ V4(S)
  -- =========================================================================
  let C1 : Cover4 α β γ δ :=
    ⟨M.image Edge4.v1 ∪ R.image Edge4.v1 ∪ CG.c1,
     M.image Edge4.v2 ∪ R.image Edge4.v2 ∪ CG.c2,
     M.image Edge4.v3 ∪ R.image Edge4.v3 ∪ CG.c3,
     S.image Edge4.v4⟩
  have hC1_cov : C1.Covers H := by
    intro e heH
    by_cases h1 : e.v1 ∈ M.image Edge4.v1
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
    by_cases h2 : e.v2 ∈ M.image Edge4.v2
    · exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h2)))
    by_cases h3 : e.v3 ∈ M.image Edge4.v3
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h3))))
    -- By maximality of M, e must hit M on v4!
    have h4 : e.v4 ∈ M.image Edge4.v4 := by
      by_contra h4
      have he_notM : e ∉ M := fun h => h1 (Finset.mem_image_of_mem Edge4.v1 h)
      have hM'_match : IsMatching4 (insert e M) := by
        intro x hx y hy hxy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · exact ⟨fun h => h1 (h ▸ Finset.mem_image_of_mem Edge4.v1 hy),
                 fun h => h2 (h ▸ Finset.mem_image_of_mem Edge4.v2 hy),
                 fun h => h3 (h ▸ Finset.mem_image_of_mem Edge4.v3 hy),
                 fun h => h4 (h ▸ Finset.mem_image_of_mem Edge4.v4 hy)⟩
        · exact ⟨fun h => h1 (h.symm ▸ Finset.mem_image_of_mem Edge4.v1 hx),
                 fun h => h2 (h.symm ▸ Finset.mem_image_of_mem Edge4.v2 hx),
                 fun h => h3 (h.symm ▸ Finset.mem_image_of_mem Edge4.v3 hx),
                 fun h => h4 (h.symm ▸ Finset.mem_image_of_mem Edge4.v4 hx)⟩
        · exact hM_match x hx y hy hxy
      have hle := le_nu4_of_matching (Finset.insert_subset heH hM_sub) hM'_match
      rw [Finset.card_insert_of_notMem he_notM, hM_card] at hle
      omega
    have heH4 : e ∈ H4 := Finset.mem_filter.mpr ⟨heH, h1, h2, h3, h4⟩
    by_cases h4S : e.v4 ∈ S.image Edge4.v4
    · exact Or.inr (Or.inr (Or.inr h4S))
    by_cases h1R : e.v1 ∈ R.image Edge4.v1
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h1R))
    by_cases h2R : e.v2 ∈ R.image Edge4.v2
    · exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h2R)))
    by_cases h3R : e.v3 ∈ R.image Edge4.v3
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h3R))))
    have herem : e ∈ H4_rem := Finset.mem_filter.mpr ⟨heH4, h4S, h1R, h2R, h3R⟩
    rcases hCG_cov ⟨e.v1, e.v2, e.v3⟩ (Finset.mem_image_of_mem _ herem) with hc1 | hc2 | hc3
    · exact Or.inl (Finset.mem_union_right _ hc1)
    · exact Or.inr (Or.inl (Finset.mem_union_right _ hc2))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ hc3)))
  have hC1_card : tau4 H ≤ 3 * ν + 10 * a3 + CG.card := by
    have hle := tau4_le_of_cover hC1_cov
    have hu1 : C1.c1.card ≤ (M.image Edge4.v1).card + (R.image Edge4.v1).card + CG.c1.card := by
      have ha := Finset.card_union_le (M.image Edge4.v1 ∪ R.image Edge4.v1) CG.c1
      have hb := Finset.card_union_le (M.image Edge4.v1) (R.image Edge4.v1)
      dsimp only [C1]; omega
    have hu2 : C1.c2.card ≤ (M.image Edge4.v2).card + (R.image Edge4.v2).card + CG.c2.card := by
      have ha := Finset.card_union_le (M.image Edge4.v2 ∪ R.image Edge4.v2) CG.c2
      have hb := Finset.card_union_le (M.image Edge4.v2) (R.image Edge4.v2)
      dsimp only [C1]; omega
    have hu3 : C1.c3.card ≤ (M.image Edge4.v3).card + (R.image Edge4.v3).card + CG.c3.card := by
      have ha := Finset.card_union_le (M.image Edge4.v3 ∪ R.image Edge4.v3) CG.c3
      have hb := Finset.card_union_le (M.image Edge4.v3) (R.image Edge4.v3)
      dsimp only [C1]; omega
    have hm1 : (M.image Edge4.v1).card ≤ M.card := Finset.card_image_le
    have hm2 : (M.image Edge4.v2).card ≤ M.card := Finset.card_image_le
    have hm3 : (M.image Edge4.v3).card ≤ M.card := Finset.card_image_le
    have hr1 : (R.image Edge4.v1).card ≤ R.card := Finset.card_image_le
    have hr2 : (R.image Edge4.v2).card ≤ R.card := Finset.card_image_le
    have hr3 : (R.image Edge4.v3).card ≤ R.card := Finset.card_image_le
    have hs4 : (S.image Edge4.v4).card ≤ S.card := Finset.card_image_le
    have hc4 : C1.c4.card = (S.image Edge4.v4).card := rfl
    simp only [Cover4.card, Cover3.card] at hle ⊢
    dsimp only [ν, a3]
    omega
  have hCov1_ineq : q3 * tau4 H ≤ 3 * q3 * ν + p3 * a1 + 2 * p3 * a2 + 10 * q3 * a3 := by
    have hmul : q3 * tau4 H ≤ q3 * (3 * ν + 10 * a3 + CG.card) := Nat.mul_le_mul_left q3 hC1_card
    have hNG_eq : NG.card = a1 + 2 * a2 := by omega
    rw [hNG_eq] at hG4_bound
    nlinarith
  -- =========================================================================
  -- COVER 2: Unified pool replacement + Lemma 3 on M2 + Lemma 5 on M1
  -- =========================================================================
  -- Unified replacement pool for each m ∈ M:
  --   m ∈ S  => {m} ∪ R_m    (card 4)
  --   m ∈ M2 => {m} ∪ fib m  (card 3)
  --   m ∈ M1 => {m} ∪ fib m  (card 2)
  --   m ∈ M0 => {m}          (card 1)
  let pool : Edge4 α β γ δ → HGraph4 α β γ δ := fun m =>
    if m ∈ S then insert m (R.filter (fun r => r.v4 = m.v4))
    else insert m (fib m)
  have hpool_props : ∀ m ∈ M, ∀ r ∈ pool m,
      r ∈ H ∧ r.v4 = m.v4 ∧ (r = m ∨ r ∈ R ∨ r ∈ Nstar) := by
    intro m hmM r hr
    dsimp only [pool] at hr
    split_ifs at hr with hmS
    · rcases Finset.mem_insert.mp hr with rfl | hrR
      · exact ⟨hM_sub hmM, rfl, Or.inl rfl⟩
      · rcases Finset.mem_filter.mp hrR with ⟨hrR', hrv4⟩
        exact ⟨(Finset.mem_filter.mp (hR_sub_H4 hrR')).1, hrv4, Or.inr (Or.inl hrR')⟩
    · rcases Finset.mem_insert.mp hr with rfl | hrN
      · exact ⟨hM_sub hmM, rfl, Or.inl rfl⟩
      · rcases Finset.mem_filter.mp hrN with ⟨hrN', hrv4⟩
        exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub hrN')).1).1,
               hrv4, Or.inr (Or.inr hrN')⟩
  have hpool_disj123_self : ∀ m ∈ M, ∀ r₁ ∈ pool m, ∀ r₂ ∈ pool m, r₁ ≠ r₂ →
      r₁.v1 ≠ r₂.v1 ∧ r₁.v2 ≠ r₂.v2 ∧ r₁.v3 ≠ r₂.v3 := by
    intro m hmM r₁ hr₁ r₂ hr₂ hne
    rcases (hpool_props m hmM r₁ hr₁).2.2 with h1m | h1R | h1N <;>
    rcases (hpool_props m hmM r₂ hr₂).2.2 with h2m | h2R | h2N
    · exact (hne (h1m.trans h2m.symm)).elim
    · rw [h1m]; have h := (Finset.mem_filter.mp (hR_sub_H4 h2R)).2
      exact ⟨fun eq => h.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v1 hmM),
             fun eq => h.2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v2 hmM),
             fun eq => h.2.2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v3 hmM)⟩
    · rw [h1m]; have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h2N)).1).2
      exact ⟨fun eq => h.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v1 hmM),
             fun eq => h.2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v2 hmM),
             fun eq => h.2.2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v3 hmM)⟩
    · rw [h2m]; have h := (Finset.mem_filter.mp (hR_sub_H4 h1R)).2
      exact ⟨fun eq => h.1 (eq ▸ Finset.mem_image_of_mem Edge4.v1 hmM),
             fun eq => h.2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v2 hmM),
             fun eq => h.2.2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v3 hmM)⟩
    · exact hR_disj123 r₁ h1R r₂ h2R hne
    · have h := (Finset.mem_filter.mp (hNstar_sub h2N)).2.2
      exact ⟨fun eq => h.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v1 h1R),
             fun eq => h.2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v2 h1R),
             fun eq => h.2.2 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v3 h1R)⟩
    · rw [h2m]; have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h1N)).1).2
      exact ⟨fun eq => h.1 (eq ▸ Finset.mem_image_of_mem Edge4.v1 hmM),
             fun eq => h.2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v2 hmM),
             fun eq => h.2.2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v3 hmM)⟩
    · have h := (Finset.mem_filter.mp (hNstar_sub h1N)).2.2
      exact ⟨fun eq => h.1 (eq ▸ Finset.mem_image_of_mem Edge4.v1 h2R),
             fun eq => h.2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v2 h2R),
             fun eq => h.2.2 (eq ▸ Finset.mem_image_of_mem Edge4.v3 h2R)⟩
    · exact hNstar_disj123 r₁ h1N r₂ h2N hne
  have hpool_disj_cross : ∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≠ m₂ →
      ∀ r₁ ∈ pool m₁, ∀ r₂ ∈ pool m₂, Disjoint4 r₁ r₂ := by
    intro m₁ hm₁ m₂ hm₂ hmne r₁ hr₁ r₂ hr₂
    have hp1 := hpool_props m₁ hm₁ r₁ hr₁
    have hp2 := hpool_props m₂ hm₂ r₂ hr₂
    have hv4ne : r₁.v4 ≠ r₂.v4 := by
      rw [hp1.2.1, hp2.2.1]; exact (hM_match m₁ hm₁ m₂ hm₂ hmne).2.2.2
    have hrne : r₁ ≠ r₂ := fun h => hv4ne (by rw [h])
    refine ⟨?_, ?_, ?_, hv4ne⟩
    · rcases hp1.2.2 with h1m | h1R | h1N <;> rcases hp2.2.2 with h2m | h2R | h2N
      · rw [h1m, h2m]; exact (hM_match m₁ hm₁ m₂ hm₂ hmne).1
      · rw [h1m]; exact fun eq => (Finset.mem_filter.mp (hR_sub_H4 h2R)).2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v1 hm₁)
      · rw [h1m]; exact fun eq => (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h2N)).1).2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v1 hm₁)
      · rw [h2m]; exact fun eq => (Finset.mem_filter.mp (hR_sub_H4 h1R)).2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v1 hm₂)
      · exact (hR_disj123 r₁ h1R r₂ h2R hrne).1
      · exact fun eq => (Finset.mem_filter.mp (hNstar_sub h2N)).2.2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v1 h1R)
      · rw [h2m]; exact fun eq => (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h1N)).1).2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v1 hm₂)
      · exact fun eq => (Finset.mem_filter.mp (hNstar_sub h1N)).2.2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v1 h2R)
      · exact (hNstar_disj123 r₁ h1N r₂ h2N hrne).1
    · rcases hp1.2.2 with h1m | h1R | h1N <;> rcases hp2.2.2 with h2m | h2R | h2N
      · rw [h1m, h2m]; exact (hM_match m₁ hm₁ m₂ hm₂ hmne).2.1
      · rw [h1m]; exact fun eq => (Finset.mem_filter.mp (hR_sub_H4 h2R)).2.2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v2 hm₁)
      · rw [h1m]; exact fun eq => (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h2N)).1).2.2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v2 hm₁)
      · rw [h2m]; exact fun eq => (Finset.mem_filter.mp (hR_sub_H4 h1R)).2.2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v2 hm₂)
      · exact (hR_disj123 r₁ h1R r₂ h2R hrne).2.1
      · exact fun eq => (Finset.mem_filter.mp (hNstar_sub h2N)).2.2.2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v2 h1R)
      · rw [h2m]; exact fun eq => (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h1N)).1).2.2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v2 hm₂)
      · exact fun eq => (Finset.mem_filter.mp (hNstar_sub h1N)).2.2.2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v2 h2R)
      · exact (hNstar_disj123 r₁ h1N r₂ h2N hrne).2.1
    · rcases hp1.2.2 with h1m | h1R | h1N <;> rcases hp2.2.2 with h2m | h2R | h2N
      · rw [h1m, h2m]; exact (hM_match m₁ hm₁ m₂ hm₂ hmne).2.2.1
      · rw [h1m]; exact fun eq => (Finset.mem_filter.mp (hR_sub_H4 h2R)).2.2.2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v3 hm₁)
      · rw [h1m]; exact fun eq => (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h2N)).1).2.2.2.1 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v3 hm₁)
      · rw [h2m]; exact fun eq => (Finset.mem_filter.mp (hR_sub_H4 h1R)).2.2.2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v3 hm₂)
      · exact (hR_disj123 r₁ h1R r₂ h2R hrne).2.2
      · exact fun eq => (Finset.mem_filter.mp (hNstar_sub h2N)).2.2.2.2 (eq.symm ▸ Finset.mem_image_of_mem Edge4.v3 h1R)
      · rw [h2m]; exact fun eq => (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h1N)).1).2.2.2.1 (eq ▸ Finset.mem_image_of_mem Edge4.v3 hm₂)
      · exact fun eq => (Finset.mem_filter.mp (hNstar_sub h1N)).2.2.2.2 (eq ▸ Finset.mem_image_of_mem Edge4.v3 h2R)
      · exact (hNstar_disj123 r₁ h1N r₂ h2N hrne).2.2
  have hpool_card_S : ∀ m ∈ S, (pool m).card = 4 := by
    intro m hmS
    have hmM := hS_sub_M hmS
    have hnot : m ∉ R.filter (fun r => r.v4 = m.v4) := fun h =>
      (Finset.mem_filter.mp (hR_sub_H4 (Finset.mem_filter.mp h).1)).2.1 (Finset.mem_image_of_mem Edge4.v1 hmM)
    simp only [pool, hmS, ↓reduceIte, Finset.card_insert_of_notMem hnot, (Finset.mem_filter.mp hmS).2]
  have hpool_card_M2 : ∀ m ∈ M2, (pool m).card = 3 := by
    intro m hm2
    have hmMS := (Finset.mem_filter.mp hm2).1
    have hmM := (Finset.mem_sdiff.mp hmMS).1
    have hmnotS := (Finset.mem_sdiff.mp hmMS).2
    have hnot : m ∉ fib m := fun h =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub (Finset.mem_filter.mp h).1)).1).2.1
        (Finset.mem_image_of_mem Edge4.v1 hmM)
    simp only [pool, hmnotS, ↓reduceIte, Finset.card_insert_of_notMem hnot, (Finset.mem_filter.mp hm2).2]
  have hpool_card_M1 : ∀ m ∈ M1, (pool m).card = 2 := by
    intro m hm1
    have hmMS := (Finset.mem_filter.mp hm1).1
    have hmM := (Finset.mem_sdiff.mp hmMS).1
    have hmnotS := (Finset.mem_sdiff.mp hmMS).2
    have hnot : m ∉ fib m := fun h =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub (Finset.mem_filter.mp h).1)).1).2.1
        (Finset.mem_image_of_mem Edge4.v1 hmM)
    simp only [pool, hmnotS, ↓reduceIte, Finset.card_insert_of_notMem hnot, (Finset.mem_filter.mp hm1).2]
  -- Base cover D = V(M0) ∪ V4(M)
  let D : Cover4 α β γ δ := ⟨M0.image Edge4.v1, M0.image Edge4.v2, M0.image Edge4.v3, M.image Edge4.v4⟩
  let H_rem : HGraph4 α β γ δ :=
    H.filter (fun e => e.v1 ∉ D.c1 ∧ e.v2 ∉ D.c2 ∧ e.v3 ∉ D.c3 ∧ e.v4 ∉ D.c4)
  -- Local slices for M2 and M1
  let slice : Edge4 α β γ δ → HGraph4 α β γ δ := fun m =>
    H_rem.filter (fun e => ∀ r ∈ pool m, HitsTriple r.v1 r.v2 r.v3 e)
  -- Fact 1: H_rem ⊆ M2.biUnion slice ∪ M1.biUnion slice!
  have hHrem_sub : H_rem ⊆ M2.biUnion slice ∪ M1.biUnion slice := by
    intro e he
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_biUnion, slice, Finset.mem_filter, not_or] at hnot
    have heH := (Finset.mem_filter.mp he).1
    have heD := (Finset.mem_filter.mp he).2
    have hrepl_ex : ∀ m ∈ M, ∃ r ∈ pool m, Disjoint4 e r := by
      intro m hmM
      have he4 : e.v4 ≠ m.v4 := fun h => heD.2.2.2 (h ▸ Finset.mem_image_of_mem Edge4.v4 hmM)
      by_cases hmS : m ∈ S
      · have hlt : ({e.v1} : Finset α).card + ({e.v2} : Finset β).card + ({e.v3} : Finset γ).card < (pool m).card := by
          rw [hpool_card_S m hmS]; simp
        obtain ⟨r, hr, h1, h2, h3⟩ := exists_miss_of_pairwise_disj123 (hpool_disj123_self m hmM) hlt
        simp only [Finset.mem_singleton] at h1 h2 h3
        exact ⟨r, hr, ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, (hpool_props m hmM r hr).2.1.symm ▸ he4⟩⟩
      · have hmMS : m ∈ M \ S := Finset.mem_sdiff.mpr ⟨hmM, hmS⟩
        rw [← hM012_union] at hmMS
        rcases Finset.mem_union.mp hmMS with hm01 | hm2
        · rcases Finset.mem_union.mp hm01 with hm0 | hm1
          · refine ⟨m, by simp [pool, hmS], ?_⟩
            exact ⟨fun h => heD.1 (h ▸ Finset.mem_image_of_mem Edge4.v1 hm0),
                   fun h => heD.2.1 (h ▸ Finset.mem_image_of_mem Edge4.v2 hm0),
                   fun h => heD.2.2.1 (h ▸ Finset.mem_image_of_mem Edge4.v3 hm0), he4⟩
          · have hno : ¬ ∀ r ∈ pool m, HitsTriple r.v1 r.v2 r.v3 e := fun h =>
              hnot.2 ⟨m, hm1, he, h⟩
            push Not at hno
            rcases hno with ⟨r, hr, hmiss⟩
            simp only [HitsTriple, not_or] at hmiss
            exact ⟨r, hr, ⟨hmiss.1, hmiss.2.1, hmiss.2.2, (hpool_props m hmM r hr).2.1.symm ▸ he4⟩⟩
        · have hno : ¬ ∀ r ∈ pool m, HitsTriple r.v1 r.v2 r.v3 e := fun h =>
            hnot.1 ⟨m, hm2, he, h⟩
          push Not at hno
          rcases hno with ⟨r, hr, hmiss⟩
          simp only [HitsTriple, not_or] at hmiss
          exact ⟨r, hr, ⟨hmiss.1, hmiss.2.1, hmiss.2.2, (hpool_props m hmM r hr).2.1.symm ▸ he4⟩⟩
    let repl : {m // m ∈ M} → Edge4 α β γ δ := fun m => Classical.choose (hrepl_ex m.1 m.2)
    have hrepl_spec : ∀ m : {m // m ∈ M}, repl m ∈ pool m.1 ∧ Disjoint4 e (repl m) :=
      fun m => Classical.choose_spec (hrepl_ex m.1 m.2)
    let M' : HGraph4 α β γ δ := M.attach.image repl
    have hM'_card : M'.card = M.card := by
      rw [Finset.card_image_of_injective, Finset.card_attach]
      intro m₁ m₂ h
      apply Subtype.ext
      apply hM_v4_inj m₁.1 m₁.2 m₂.1 m₂.2
      rw [← (hpool_props m₁.1 m₁.2 (repl m₁) (hrepl_spec m₁).1).2.1,
          ← (hpool_props m₂.1 m₂.2 (repl m₂) (hrepl_spec m₂).1).2.1, h]
    have he_notM' : e ∉ M' := fun h => by
      rcases Finset.mem_image.mp h with ⟨m, _, hm⟩
      exact (hrepl_spec m).2.1 (by rw [hm])
    have hM''_sub : insert e M' ⊆ H := Finset.insert_subset heH (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      exact (hpool_props m.1 m.2 _ (hrepl_spec m).1).1)
    have hM''_match : IsMatching4 (insert e M') := by
      intro x hx y hy hxy
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩; exact (hrepl_spec m).2
      · rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩; exact disjoint4_symm (hrepl_spec m).2
      · rcases Finset.mem_image.mp hx with ⟨m₁, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨m₂, _, rfl⟩
        have hmne : m₁.1 ≠ m₂.1 := fun h => hxy (by congr 1; exact Subtype.ext h)
        exact hpool_disj_cross m₁.1 m₁.2 m₂.1 m₂.2 hmne _ (hrepl_spec m₁).1 _ (hrepl_spec m₂).1
    have hle := le_nu4_of_matching hM''_sub hM''_match
    rw [Finset.card_insert_of_notMem he_notM', hM'_card, hM_card] at hle
    omega
  -- Fact 2: For every m ∈ M2, tau4 (slice m) ≤ 2!
  have hM2_tau2 : ∀ m ∈ M2, tau4 (slice m) ≤ 2 := by
    intro m hm2
    have hmMS := (Finset.mem_filter.mp hm2).1
    have hmM := (Finset.mem_sdiff.mp hmMS).1
    have hmnotS := (Finset.mem_sdiff.mp hmMS).2
    have hfib2 : (fib m).card = 2 := (Finset.mem_filter.mp hm2).2
    obtain ⟨g1, g2, hg12ne, hfib_eq⟩ := Finset.card_eq_two.mp hfib2
    have hg1_pool : g1 ∈ pool m := by simp [pool, hmnotS, hfib_eq]
    have hg2_pool : g2 ∈ pool m := by simp [pool, hmnotS, hfib_eq]
    have hm_pool : m ∈ pool m := by simp [pool, hmnotS]
    have hmg1_ne : m ≠ g1 := fun h => by
      have : g1 ∈ fib m := by rw [hfib_eq]; simp
      rw [← h] at this
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub (Finset.mem_filter.mp this).1)).1).2.1
        (Finset.mem_image_of_mem Edge4.v1 hmM)
    have hmg2_ne : m ≠ g2 := fun h => by
      have : g2 ∈ fib m := by rw [hfib_eq]; simp
      rw [← h] at this
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub (Finset.mem_filter.mp this).1)).1).2.1
        (Finset.mem_image_of_mem Edge4.v1 hmM)
    have hd_mg1 := hpool_disj123_self m hmM m hm_pool g1 hg1_pool hmg1_ne
    have hd_mg2 := hpool_disj123_self m hmM m hm_pool g2 hg2_pool hmg2_ne
    have hd_g12 := hpool_disj123_self m hmM g1 hg1_pool g2 hg2_pool hg12ne
    -- Every f ∈ slice m uses all 3 of its (v1, v2, v3) vertices inside {m, g1, g2}!
    have hinside : ∀ f ∈ slice m,
        (f.v1 = m.v1 ∨ f.v1 = g1.v1 ∨ f.v1 = g2.v1) ∧
        (f.v2 = m.v2 ∨ f.v2 = g1.v2 ∨ f.v2 = g2.v2) ∧
        (f.v3 = m.v3 ∨ f.v3 = g1.v3 ∨ f.v3 = g2.v3) := fun f hf =>
      hits_three_disj_triples hd_mg1 hd_mg2 hd_g12
        ((Finset.mem_filter.mp hf).2 m hm_pool)
        ((Finset.mem_filter.mp hf).2 g1 hg1_pool)
        ((Finset.mem_filter.mp hf).2 g2 hg2_pool)
    -- slice m is intersecting!
    have hint : IsIntersecting4 (slice m) := by
      intro f1 hf1 f2 hf2
      rw [intersect4_iff_not_disjoint4]
      intro hdisj
      have hdisj_M : ∀ f ∈ slice m, ∀ m' ∈ M.erase m, Disjoint4 f m' := by
        intro f hf m' hm'
        have hm'M := Finset.mem_of_mem_erase hm'
        have hm'ne := Finset.ne_of_mem_erase hm'
        have hfrem := (Finset.mem_filter.mp hf).1
        have hf4 : f.v4 ≠ m'.v4 := fun h =>
          (Finset.mem_filter.mp hfrem).2.2.2.2 (h ▸ Finset.mem_image_of_mem Edge4.v4 hm'M)
        have hdm := hpool_disj_cross m hmM m' hm'M hm'ne.symm m hm_pool m' (by
          dsimp only [pool]; split_ifs <;> exact Finset.mem_insert_self _ _)
        have hdg1 := hpool_disj_cross m hmM m' hm'M hm'ne.symm g1 hg1_pool m' (by
          dsimp only [pool]; split_ifs <;> exact Finset.mem_insert_self _ _)
        have hdg2 := hpool_disj_cross m hmM m' hm'M hm'ne.symm g2 hg2_pool m' (by
          dsimp only [pool]; split_ifs <;> exact Finset.mem_insert_self _ _)
        rcases hinside f hf with ⟨hi1, hi2, hi3⟩
        refine ⟨?_, ?_, ?_, hf4⟩
        · rcases hi1 with h | h | h
          · exact h.symm ▸ hdm.1
          · exact h.symm ▸ hdg1.1
          · exact h.symm ▸ hdg2.1
        · rcases hi2 with h | h | h
          · exact h.symm ▸ hdm.2.1
          · exact h.symm ▸ hdg1.2.1
          · exact h.symm ▸ hdg2.2.1
        · rcases hi3 with h | h | h
          · exact h.symm ▸ hdm.2.2.1
          · exact h.symm ▸ hdg1.2.2.1
          · exact h.symm ▸ hdg2.2.2.1
      let M' := insert f1 (insert f2 (M.erase m))
      have hf1H := (Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1).1
      have hf2H := (Finset.mem_filter.mp (Finset.mem_filter.mp hf2).1).1
      have hf1_not : f1 ∉ M.erase m := fun h => (hdisj_M f1 hf1 f1 h).1 rfl
      have hf2_not : f2 ∉ M.erase m := fun h => (hdisj_M f2 hf2 f2 h).1 rfl
      have hf12_ne : f1 ≠ f2 := fun h => hdisj.1 (by rw [h])
      have hM'_sub : M' ⊆ H :=
        Finset.insert_subset hf1H (Finset.insert_subset hf2H ((Finset.erase_subset _ _).trans hM_sub))
      have hM'_match : IsMatching4 M' := by
        intro x hx y hy hxy
        simp only [M', Finset.mem_insert] at hx hy
        rcases hx with hx1 | hx2 | hx <;> rcases hy with hy1 | hy2 | hy
        · exact (hxy (hx1.trans hy1.symm)).elim
        · rw [hx1, hy2]; exact hdisj
        · rw [hx1]; exact hdisj_M f1 hf1 y hy
        · rw [hx2, hy1]; exact disjoint4_symm hdisj
        · exact (hxy (hx2.trans hy2.symm)).elim
        · rw [hx2]; exact hdisj_M f2 hf2 y hy
        · rw [hy1]; exact disjoint4_symm (hdisj_M f1 hf1 x hx)
        · rw [hy2]; exact disjoint4_symm (hdisj_M f2 hf2 x hx)
        · exact hM_match x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have hcard_M' : M'.card = M.card + 1 := by
        have h1 : f1 ∉ insert f2 (M.erase m) := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hf12_ne, hf1_not⟩
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hf2_not,
            Finset.card_erase_of_mem hmM]
        have hpos : 0 < M.card := Finset.card_pos.mpr ⟨m, hmM⟩
        omega
      have hle := le_nu4_of_matching hM'_sub hM'_match
      rw [hcard_M', hM_card] at hle
      omega
    exact two_disjoint_triples hd_mg1.1 hd_mg1.2.1 hd_mg1.2.2 hint
      (fun e he => ⟨(Finset.mem_filter.mp he).2 m hm_pool, (Finset.mem_filter.mp he).2 g1 hg1_pool⟩)
  have htau_M2 : tau4 (M2.biUnion slice) ≤ 2 * a2 := by
    calc tau4 (M2.biUnion slice)
        ≤ ∑ m ∈ M2, tau4 (slice m) := tau4_biUnion_le M2 slice
      _ ≤ ∑ _m ∈ M2, 2 := Finset.sum_le_sum hM2_tau2
      _ = M2.card * 2 := by simp
      _ = 2 * a2 := by dsimp only [a2]; omega
  -- Fact 3: Apply Lemma 5 (residual_eight_thirds) to M1.biUnion slice => 3 * tau4 ≤ 8 * a1!
  have hM1_g_ex : ∀ m ∈ M1, ∃ g, fib m = {g} := fun m hm1 =>
    Finset.card_eq_one.mp (Finset.mem_filter.mp hm1).2
  let g1Of : Edge4 α β γ δ → Edge4 α β γ δ := fun m =>
    if hm : m ∈ M1 then Classical.choose (hM1_g_ex m hm) else m
  have hg1Of_eq : ∀ m ∈ M1, fib m = {g1Of m} := fun m hm => by
    simp only [g1Of, hm, ↓reduceDIte]; exact Classical.choose_spec (hM1_g_ex m hm)
  have hg1Of_pool : ∀ m ∈ M1, pool m = {m, g1Of m} := fun m hm => by
    have hmnotS := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2
    simp only [pool, hmnotS, ↓reduceIte, hg1Of_eq m hm]
  have hM1_disj_mg : ∀ m ∈ M1,
      m.v1 ≠ (g1Of m).v1 ∧ m.v2 ≠ (g1Of m).v2 ∧ m.v3 ≠ (g1Of m).v3 := by
    intro m hm1
    have hmM := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm1).1).1
    have hpool_eq := hg1Of_pool m hm1
    have hm_in : m ∈ pool m := by rw [hpool_eq]; simp
    have hg_in : g1Of m ∈ pool m := by rw [hpool_eq]; simp
    have hne : m ≠ g1Of m := fun h => by
      have : g1Of m ∈ fib m := by rw [hg1Of_eq m hm1]; simp
      rw [← h] at this
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub (Finset.mem_filter.mp this).1)).1).2.1
        (Finset.mem_image_of_mem Edge4.v1 hmM)
    exact hpool_disj123_self m hmM m hm_in (g1Of m) hg_in hne
  have htau_M1 : 3 * tau4 (M1.biUnion slice) ≤ 8 * a1 := by
    let U1 : Finset α := M1.image Edge4.v1 ∪ M1.image (fun m => (g1Of m).v1)
    let U2 : Finset β := M1.image Edge4.v2 ∪ M1.image (fun m => (g1Of m).v2)
    let U3 : Finset γ := M1.image Edge4.v3 ∪ M1.image (fun m => (g1Of m).v3)
    have hCore_M1 : ∀ m ∈ M1,
        CoreIntersect m.v1 (g1Of m).v1 m.v2 (g1Of m).v2 m.v3 (g1Of m).v3 U1 U2 U3 (slice m) := by
      intro m hm1 e he hcond f hf
      rw [intersect4_iff_not_disjoint4]
      intro hdisj
      have hmM := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm1).1).1
      have hpool_m := hg1Of_pool m hm1
      have hmg := hM1_disj_mg m hm1
      have he_rem := (Finset.mem_filter.mp he).1
      have hf_rem := (Finset.mem_filter.mp hf).1
      have heH := (Finset.mem_filter.mp he_rem).1
      have hfH := (Finset.mem_filter.mp hf_rem).1
      have heD := (Finset.mem_filter.mp he_rem).2
      have hfD := (Finset.mem_filter.mp hf_rem).2
      -- Count vertices of e and f outside pool m!
      -- Helper: any edge x ∈ slice m has at most 1 coordinate outside {m, g1Of m}!
      have hout_le_one : ∀ x ∈ slice m,
          (({x.v1} \ {m.v1, (g1Of m).v1} : Finset α).card +
           ({x.v2} \ {m.v2, (g1Of m).v2} : Finset β).card +
           ({x.v3} \ {m.v3, (g1Of m).v3} : Finset γ).card) ≤ 1 := by
        intro x hx
        have hxm : HitsTriple m.v1 m.v2 m.v3 x := (Finset.mem_filter.mp hx).2 m (by rw [hpool_m]; simp)
        have hxg : HitsTriple (g1Of m).v1 (g1Of m).v2 (g1Of m).v3 x :=
          (Finset.mem_filter.mp hx).2 (g1Of m) (by rw [hpool_m]; simp)
        have h1_le : ({x.v1} \ {m.v1, (g1Of m).v1} : Finset α).card ≤ 1 :=
          le_trans (Finset.card_le_card Finset.sdiff_subset) (by simp)
        have h2_le : ({x.v2} \ {m.v2, (g1Of m).v2} : Finset β).card ≤ 1 :=
          le_trans (Finset.card_le_card Finset.sdiff_subset) (by simp)
        have h3_le : ({x.v3} \ {m.v3, (g1Of m).v3} : Finset γ).card ≤ 1 :=
          le_trans (Finset.card_le_card Finset.sdiff_subset) (by simp)
        rcases hxm with a1 | a2 | a3 <;> rcases hxg with b1 | b2 | b3
        · exact (hmg.1 (a1.symm.trans b1)).elim
        · have c1 : ({x.v1} \ {m.v1, (g1Of m).v1} : Finset α).card = 0 := by simp [a1]
          have c2 : ({x.v2} \ {m.v2, (g1Of m).v2} : Finset β).card = 0 := by simp [b2]
          omega
        · have c1 : ({x.v1} \ {m.v1, (g1Of m).v1} : Finset α).card = 0 := by simp [a1]
          have c3 : ({x.v3} \ {m.v3, (g1Of m).v3} : Finset γ).card = 0 := by simp [b3]
          omega
        · have c1 : ({x.v1} \ {m.v1, (g1Of m).v1} : Finset α).card = 0 := by simp [b1]
          have c2 : ({x.v2} \ {m.v2, (g1Of m).v2} : Finset β).card = 0 := by simp [a2]
          omega
        · exact (hmg.2.1 (a2.symm.trans b2)).elim
        · have c2 : ({x.v2} \ {m.v2, (g1Of m).v2} : Finset β).card = 0 := by simp [a2]
          have c3 : ({x.v3} \ {m.v3, (g1Of m).v3} : Finset γ).card = 0 := by simp [b3]
          omega
        · have c1 : ({x.v1} \ {m.v1, (g1Of m).v1} : Finset α).card = 0 := by simp [b1]
          have c3 : ({x.v3} \ {m.v3, (g1Of m).v3} : Finset γ).card = 0 := by simp [a3]
          omega
        · have c2 : ({x.v2} \ {m.v2, (g1Of m).v2} : Finset β).card = 0 := by simp [b2]
          have c3 : ({x.v3} \ {m.v3, (g1Of m).v3} : Finset γ).card = 0 := by simp [a3]
          omega
        · exact (hmg.2.2 (a3.symm.trans b3)).elim
      let e1out : Finset α := {e.v1} \ {m.v1, (g1Of m).v1}
      let e2out : Finset β := {e.v2} \ {m.v2, (g1Of m).v2}
      let e3out : Finset γ := {e.v3} \ {m.v3, (g1Of m).v3}
      let f1out : Finset α := {f.v1} \ {m.v1, (g1Of m).v1}
      let f2out : Finset β := {f.v2} \ {m.v2, (g1Of m).v2}
      let f3out : Finset γ := {f.v3} \ {m.v3, (g1Of m).v3}
      have he_out_le : e1out.card + e2out.card + e3out.card ≤ 1 := hout_le_one e he
      have hf_out_le : f1out.card + f2out.card + f3out.card ≤ 1 := hout_le_one f hf
      -- Furthermore, under hcond, e has ZERO vertices in U \ {m, g1Of m}!
      have he_no_U_out :
          (e1out.filter (· ∈ U1)).card + (e2out.filter (· ∈ U2)).card + (e3out.filter (· ∈ U3)).card = 0 := by
        rcases hcond with ⟨d1, d2, d3⟩ | hn1 | hn2 | hn3
        · have c1 : e1out = ∅ := by
            ext x; simp only [e1out, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
              Finset.notMem_empty, iff_false, not_and, not_not]; rintro rfl; exact d1
          have c2 : e2out = ∅ := by
            ext x; simp only [e2out, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
              Finset.notMem_empty, iff_false, not_and, not_not]; rintro rfl; exact d2
          have c3 : e3out = ∅ := by
            ext x; simp only [e3out, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
              Finset.notMem_empty, iff_false, not_and, not_not]; rintro rfl; exact d3
          rw [c1, c2, c3]; simp
        · have ha1 : e.v1 ≠ m.v1 := fun h => hn1 (Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem Edge4.v1 hm1))
          have hb1 : e.v1 ≠ (g1Of m).v1 := fun h => hn1 (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem (fun x => (g1Of x).v1) hm1))
          have h1eq : e1out.card = 1 := by
            have : e1out = {e.v1} := by
              ext x; simp only [e1out, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, not_or]
              exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ ha1, h.symm ▸ hb1⟩⟩
            rw [this, Finset.card_singleton]
          have h1f : (e1out.filter (· ∈ U1)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx; rw [Finset.mem_singleton.mp (Finset.mem_sdiff.mp hx).1]; exact hn1
          have h2f : (e2out.filter (· ∈ U2)).card ≤ e2out.card := Finset.card_filter_le _ _
          have h3f : (e3out.filter (· ∈ U3)).card ≤ e3out.card := Finset.card_filter_le _ _
          omega
        · have ha2 : e.v2 ≠ m.v2 := fun h => hn2 (Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem Edge4.v2 hm1))
          have hb2 : e.v2 ≠ (g1Of m).v2 := fun h => hn2 (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem (fun x => (g1Of x).v2) hm1))
          have h2eq : e2out.card = 1 := by
            have : e2out = {e.v2} := by
              ext x; simp only [e2out, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, not_or]
              exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ ha2, h.symm ▸ hb2⟩⟩
            rw [this, Finset.card_singleton]
          have h2f : (e2out.filter (· ∈ U2)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx; rw [Finset.mem_singleton.mp (Finset.mem_sdiff.mp hx).1]; exact hn2
          have h1f : (e1out.filter (· ∈ U1)).card ≤ e1out.card := Finset.card_filter_le _ _
          have h3f : (e3out.filter (· ∈ U3)).card ≤ e3out.card := Finset.card_filter_le _ _
          omega
        · have ha3 : e.v3 ≠ m.v3 := fun h => hn3 (Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem Edge4.v3 hm1))
          have hb3 : e.v3 ≠ (g1Of m).v3 := fun h => hn3 (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem (fun x => (g1Of x).v3) hm1))
          have h3eq : e3out.card = 1 := by
            have : e3out = {e.v3} := by
              ext x; simp only [e3out, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, not_or]
              exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ ha3, h.symm ▸ hb3⟩⟩
            rw [this, Finset.card_singleton]
          have h3f : (e3out.filter (· ∈ U3)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx; rw [Finset.mem_singleton.mp (Finset.mem_sdiff.mp hx).1]; exact hn3
          have h1f : (e1out.filter (· ∈ U1)).card ≤ e1out.card := Finset.card_filter_le _ _
          have h2f : (e2out.filter (· ∈ U2)).card ≤ e2out.card := Finset.card_filter_le _ _
          omega
      -- Now for every m' ∈ M.erase m, find r ∈ pool m' disjoint from BOTH e and f!
      let A1 : Finset α := e1out ∪ f1out
      let A2 : Finset β := e2out ∪ f2out
      let A3 : Finset γ := e3out ∪ f3out
      have hA_le2 : A1.card + A2.card + A3.card ≤ 2 := by
        have hu1 := Finset.card_union_le e1out f1out
        have hu2 := Finset.card_union_le e2out f2out
        have hu3 := Finset.card_union_le e3out f3out
        dsimp only [A1, A2, A3]; omega
      -- Any r ∈ pool m' (m' ≠ m) that misses A1, A2, A3 is disjoint from BOTH e and f!
      have hmiss_disj : ∀ m' ∈ M.erase m, ∀ r ∈ pool m',
          r.v1 ∉ A1 → r.v2 ∉ A2 → r.v3 ∉ A3 → Disjoint4 e r ∧ Disjoint4 f r := by
        intro m' hm' r hr h1A h2A h3A
        have hm'M := Finset.mem_of_mem_erase hm'
        have hm'ne := Finset.ne_of_mem_erase hm'
        have hdm := hpool_disj_cross m hmM m' hm'M hm'ne.symm m (by rw [hpool_m]; simp) r hr
        have hdg := hpool_disj_cross m hmM m' hm'M hm'ne.symm (g1Of m) (by rw [hpool_m]; simp) r hr
        have he4 : e.v4 ≠ r.v4 := by
          rw [(hpool_props m' hm'M r hr).2.1]
          exact fun h => heD.2.2.2 (h ▸ Finset.mem_image_of_mem Edge4.v4 hm'M)
        have hf4 : f.v4 ≠ r.v4 := by
          rw [(hpool_props m' hm'M r hr).2.1]
          exact fun h => hfD.2.2.2 (h ▸ Finset.mem_image_of_mem Edge4.v4 hm'M)
        constructor
        · refine ⟨?_, ?_, ?_, he4⟩
          · intro h; apply h1A; rw [← h]
            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun eq => hdm.1 (eq.symm.trans h), fun eq => hdg.1 (eq.symm.trans h)⟩⟩)
          · intro h; apply h2A; rw [← h]
            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun eq => hdm.2.1 (eq.symm.trans h), fun eq => hdg.2.1 (eq.symm.trans h)⟩⟩)
          · intro h; apply h3A; rw [← h]
            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun eq => hdm.2.2.1 (eq.symm.trans h), fun eq => hdg.2.2.1 (eq.symm.trans h)⟩⟩)
        · refine ⟨?_, ?_, ?_, hf4⟩
          · intro h; apply h1A; rw [← h]
            exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun eq => hdm.1 (eq.symm.trans h), fun eq => hdg.1 (eq.symm.trans h)⟩⟩)
          · intro h; apply h2A; rw [← h]
            exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun eq => hdm.2.1 (eq.symm.trans h), fun eq => hdg.2.1 (eq.symm.trans h)⟩⟩)
          · intro h; apply h3A; rw [← h]
            exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self _, by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun eq => hdm.2.2.1 (eq.symm.trans h), fun eq => hdg.2.2.1 (eq.symm.trans h)⟩⟩)
      have hrepl2_ex : ∀ m' ∈ M.erase m, ∃ r ∈ pool m', Disjoint4 e r ∧ Disjoint4 f r := by
        intro m' hm'
        have hm'M := Finset.mem_of_mem_erase hm'
        by_cases hm'S : m' ∈ S
        · have hlt : A1.card + A2.card + A3.card < (pool m').card := by
            rw [hpool_card_S m' hm'S]; omega
          obtain ⟨r, hr, h1, h2, h3⟩ := exists_miss_of_pairwise_disj123 (hpool_disj123_self m' hm'M) hlt
          exact ⟨r, hr, hmiss_disj m' hm' r hr h1 h2 h3⟩
        · have hm'MS : m' ∈ M \ S := Finset.mem_sdiff.mpr ⟨hm'M, hm'S⟩
          rw [← hM012_union] at hm'MS
          rcases Finset.mem_union.mp hm'MS with hm'01 | hm'2
          · rcases Finset.mem_union.mp hm'01 with hm'0 | hm'1
            · refine ⟨m', by simp [pool, hm'S], ?_, ?_⟩
              · exact ⟨fun h => heD.1 (h ▸ Finset.mem_image_of_mem Edge4.v1 hm'0),
                       fun h => heD.2.1 (h ▸ Finset.mem_image_of_mem Edge4.v2 hm'0),
                       fun h => heD.2.2.1 (h ▸ Finset.mem_image_of_mem Edge4.v3 hm'0),
                       fun h => heD.2.2.2 (h ▸ Finset.mem_image_of_mem Edge4.v4 hm'M)⟩
              · exact ⟨fun h => hfD.1 (h ▸ Finset.mem_image_of_mem Edge4.v1 hm'0),
                       fun h => hfD.2.1 (h ▸ Finset.mem_image_of_mem Edge4.v2 hm'0),
                       fun h => hfD.2.2.1 (h ▸ Finset.mem_image_of_mem Edge4.v3 hm'0),
                       fun h => hfD.2.2.2 (h ▸ Finset.mem_image_of_mem Edge4.v4 hm'M)⟩
            · -- m' ∈ M1: every vertex of pool m' lies in U1, U2, U3!
              let B1 := A1.filter (· ∈ U1)
              let B2 := A2.filter (· ∈ U2)
              let B3 := A3.filter (· ∈ U3)
              have hB_le1 : B1.card + B2.card + B3.card ≤ 1 := by
                have hb1 : B1.card ≤ (e1out.filter (· ∈ U1)).card + f1out.card := by
                  have hsub : B1 ⊆ (e1out.filter (· ∈ U1)) ∪ f1out := by
                    intro x hx
                    rcases Finset.mem_filter.mp hx with ⟨hxA, hxU⟩
                    rcases Finset.mem_union.mp hxA with h | h
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hxU⟩)
                    · exact Finset.mem_union_right _ h
                  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
                have hb2 : B2.card ≤ (e2out.filter (· ∈ U2)).card + f2out.card := by
                  have hsub : B2 ⊆ (e2out.filter (· ∈ U2)) ∪ f2out := by
                    intro x hx
                    rcases Finset.mem_filter.mp hx with ⟨hxA, hxU⟩
                    rcases Finset.mem_union.mp hxA with h | h
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hxU⟩)
                    · exact Finset.mem_union_right _ h
                  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
                have hb3 : B3.card ≤ (e3out.filter (· ∈ U3)).card + f3out.card := by
                  have hsub : B3 ⊆ (e3out.filter (· ∈ U3)) ∪ f3out := by
                    intro x hx
                    rcases Finset.mem_filter.mp hx with ⟨hxA, hxU⟩
                    rcases Finset.mem_union.mp hxA with h | h
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hxU⟩)
                    · exact Finset.mem_union_right _ h
                  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
                omega
              have hlt : B1.card + B2.card + B3.card < (pool m').card := by
                rw [hpool_card_M1 m' hm'1]; omega
              obtain ⟨r, hr, h1B, h2B, h3B⟩ := exists_miss_of_pairwise_disj123 (hpool_disj123_self m' hm'M) hlt
              have hrU : r.v1 ∈ U1 ∧ r.v2 ∈ U2 ∧ r.v3 ∈ U3 := by
                rw [hg1Of_pool m' hm'1] at hr
                simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl
                · exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Edge4.v1 hm'1),
                         Finset.mem_union_left _ (Finset.mem_image_of_mem Edge4.v2 hm'1),
                         Finset.mem_union_left _ (Finset.mem_image_of_mem Edge4.v3 hm'1)⟩
                · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => (g1Of x).v1) hm'1),
                         Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => (g1Of x).v2) hm'1),
                         Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => (g1Of x).v3) hm'1)⟩
              have h1A : r.v1 ∉ A1 := fun h => h1B (Finset.mem_filter.mpr ⟨h, hrU.1⟩)
              have h2A : r.v2 ∉ A2 := fun h => h2B (Finset.mem_filter.mpr ⟨h, hrU.2.1⟩)
              have h3A : r.v3 ∉ A3 := fun h => h3B (Finset.mem_filter.mpr ⟨h, hrU.2.2⟩)
              exact ⟨r, hr, hmiss_disj m' hm' r hr h1A h2A h3A⟩
          · have hlt : A1.card + A2.card + A3.card < (pool m').card := by
              rw [hpool_card_M2 m' hm'2]; omega
            obtain ⟨r, hr, h1, h2, h3⟩ := exists_miss_of_pairwise_disj123 (hpool_disj123_self m' hm'M) hlt
            exact ⟨r, hr, hmiss_disj m' hm' r hr h1 h2 h3⟩
      -- Assemble matching of size ν + 1!
      let repl2 : {m' // m' ∈ M.erase m} → Edge4 α β γ δ := fun m' => Classical.choose (hrepl2_ex m'.1 m'.2)
      have hrepl2_spec : ∀ m' : {m' // m' ∈ M.erase m},
          repl2 m' ∈ pool m'.1 ∧ Disjoint4 e (repl2 m') ∧ Disjoint4 f (repl2 m') :=
        fun m' => Classical.choose_spec (hrepl2_ex m'.1 m'.2)
      let M' := (M.erase m).attach.image repl2
      have hM'_card : M'.card = (M.erase m).card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        intro x y h
        apply Subtype.ext
        apply hM_v4_inj x.1 (Finset.mem_of_mem_erase x.2) y.1 (Finset.mem_of_mem_erase y.2)
        rw [← (hpool_props x.1 (Finset.mem_of_mem_erase x.2) _ (hrepl2_spec x).1).2.1,
            ← (hpool_props y.1 (Finset.mem_of_mem_erase y.2) _ (hrepl2_spec y).1).2.1, h]
      have he_notM' : e ∉ M' := fun h => by
        rcases Finset.mem_image.mp h with ⟨m', _, hm'⟩; exact (hrepl2_spec m').2.1.1 (by rw [hm'])
      have hf_notM' : f ∉ M' := fun h => by
        rcases Finset.mem_image.mp h with ⟨m', _, hm'⟩; exact (hrepl2_spec m').2.2.1 (by rw [hm'])
      have hef_ne : e ≠ f := fun h => hdisj.1 (by rw [h])
      let M'' := insert e (insert f M')
      have hM''_sub : M'' ⊆ H := Finset.insert_subset heH (Finset.insert_subset hfH (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨m', _, rfl⟩
        exact (hpool_props m'.1 (Finset.mem_of_mem_erase m'.2) _ (hrepl2_spec m').1).1))
      have hM''_match : IsMatching4 M'' := by
        intro x hx y hy hxy
        simp only [M'', Finset.mem_insert] at hx hy
        rcases hx with hx1 | hx2 | hx <;> rcases hy with hy1 | hy2 | hy
        · exact (hxy (hx1.trans hy1.symm)).elim
        · rw [hx1, hy2]; exact hdisj
        · rw [hx1]; rcases Finset.mem_image.mp hy with ⟨m', _, rfl⟩; exact (hrepl2_spec m').2.1
        · rw [hx2, hy1]; exact disjoint4_symm hdisj
        · exact (hxy (hx2.trans hy2.symm)).elim
        · rw [hx2]; rcases Finset.mem_image.mp hy with ⟨m', _, rfl⟩; exact (hrepl2_spec m').2.2
        · rw [hy1]; rcases Finset.mem_image.mp hx with ⟨m', _, rfl⟩; exact disjoint4_symm (hrepl2_spec m').2.1
        · rw [hy2]; rcases Finset.mem_image.mp hx with ⟨m', _, rfl⟩; exact disjoint4_symm (hrepl2_spec m').2.2
        · rcases Finset.mem_image.mp hx with ⟨m₁, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨m₂, _, rfl⟩
          have hmne : m₁.1 ≠ m₂.1 := fun h => hxy (by congr 1; exact Subtype.ext h)
          exact hpool_disj_cross m₁.1 (Finset.mem_of_mem_erase m₁.2) m₂.1 (Finset.mem_of_mem_erase m₂.2)
            hmne _ (hrepl2_spec m₁).1 _ (hrepl2_spec m₂).1
      have hcard_M'' : M''.card = M.card + 1 := by
        have h1 : e ∉ insert f M' := by simp only [Finset.mem_insert, not_or]; exact ⟨hef_ne, he_notM'⟩
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hf_notM',
            hM'_card, Finset.card_erase_of_mem hmM]
        have hpos : 0 < M.card := Finset.card_pos.mpr ⟨m, hmM⟩
        omega
      have hle := le_nu4_of_matching hM''_sub hM''_match
      rw [hcard_M'', hM_card] at hle
      omega
    exact residual_eight_thirds M1
      Edge4.v1 (fun m => (g1Of m).v1)
      Edge4.v2 (fun m => (g1Of m).v2)
      Edge4.v3 (fun m => (g1Of m).v3)
      (M1.biUnion slice) slice (Finset.Subset.refl _)
      (fun m hm => (hM1_disj_mg m hm).1)
      (fun m hm => (hM1_disj_mg m hm).2.1)
      (fun m hm => (hM1_disj_mg m hm).2.2)
      (fun m hm e he => ⟨(Finset.mem_filter.mp he).2 m (by rw [hg1Of_pool m hm]; simp),
                         (Finset.mem_filter.mp he).2 (g1Of m) (by rw [hg1Of_pool m hm]; simp)⟩)
      hCore_M1
  -- Assemble Cover 2 bound: 3 * tau4 H + a1 + 3 * a2 + 9 * a3 ≤ 12 * ν!
  have htau_H_le : tau4 H ≤ D.card + tau4 H_rem := by
    obtain ⟨CR, hCR_cov, hCR_card⟩ := exists_min_cover4 H_rem
    let C := D.union CR
    have hC_cov : C.Covers H := by
      intro e heH
      by_cases h1 : e.v1 ∈ D.c1
      · exact Or.inl (Finset.mem_union_left _ h1)
      by_cases h2 : e.v2 ∈ D.c2
      · exact Or.inr (Or.inl (Finset.mem_union_left _ h2))
      by_cases h3 : e.v3 ∈ D.c3
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h3)))
      by_cases h4 : e.v4 ∈ D.c4
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ h4)))
      have herem : e ∈ H_rem := Finset.mem_filter.mpr ⟨heH, h1, h2, h3, h4⟩
      rcases hCR_cov e herem with h | h | h | h
      · exact Or.inl (Finset.mem_union_right _ h)
      · exact Or.inr (Or.inl (Finset.mem_union_right _ h))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ h)))
    have hle := tau4_le_of_cover hC_cov
    have hu : C.card ≤ D.card + CR.card := Cover4.card_union_le D CR
    omega
  have hD_card : D.card ≤ 3 * M0.card + M.card := by
    have h1 : (M0.image Edge4.v1).card ≤ M0.card := Finset.card_image_le
    have h2 : (M0.image Edge4.v2).card ≤ M0.card := Finset.card_image_le
    have h3 : (M0.image Edge4.v3).card ≤ M0.card := Finset.card_image_le
    have h4 : (M.image Edge4.v4).card ≤ M.card := Finset.card_image_le
    simp only [Cover4.card, D]
    omega
  have htau_Hrem : tau4 H_rem ≤ tau4 (M2.biUnion slice) + tau4 (M1.biUnion slice) :=
    le_trans (tau4_mono hHrem_sub) (tau4_union_le _ _)
  have hCov2_ineq : 3 * tau4 H + a1 + 3 * a2 + 9 * a3 ≤ 12 * ν := by
    dsimp only [ν] at hM_part_card ⊢
    omega
  -- =========================================================================
  -- EXACT RATIONAL COMBINATION: 1 * Cov1 + p3 * Cov2!
  -- =========================================================================
  nlinarith

/-- **Main Unconditional Theorem ($r = 4$ Ryser Universal Linear Bound):**
    For every finite 4-partite 4-uniform hypergraph `H`,
      `64 * τ(H) ≤ 249 * ν(H)`   (i.e. `τ(H) ≤ (249/64) ν(H) = 3.890625 ν(H)`).
    Unconditionally verified with zero custom axioms and zero topological assumptions. -/
theorem ryser4_universal_bound (H : HGraph4 α β γ δ) :
    64 * tau4 H ≤ 249 * nu4 H := by
  have h := ryser4_parametric_bound (p3 := 19) (q3 := 7) (by omega)
    (fun G => ryser3_elementary_bound G) H
  simpa using h

/-- **Aharoni-Conditional Corollary:**
    Assuming Aharoni's $r = 3$ theorem (`τ(G) ≤ 2 * ν(G)`) as an explicit hypothesis
    (with no custom axioms), every finite 4-partite 4-uniform hypergraph `H` satisfies
      `7 * τ(H) ≤ 27 * ν(H)`   (i.e. `τ(H) ≤ (27/7) ν(H) ≈ 3.85714 ν(H)`). -/
theorem ryser4_given_aharoni
    (hAharoni : ∀ G : HGraph3 α β γ, tau3 G ≤ 2 * nu3 G)
    (H : HGraph4 α β γ δ) :
    7 * tau4 H ≤ 27 * nu4 H := by
  have h := ryser4_parametric_bound (p3 := 2) (q3 := 1) (by omega)
    (fun G => by simpa using hAharoni G) H
  simpa using h

end MainBound

end Ryser4
