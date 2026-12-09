import Ryser4.Konig

/-!
# Elementary Universal Bound for $r = 3$ Ryser's Conjecture (Lemma 2)

Using only König's theorem (with zero topological machinery), we prove unconditionally that
every finite 3-partite 3-uniform hypergraph `G` satisfies:
  `7 * tau3 G ≤ 19 * nu3 G`   (i.e. `τ(G) ≤ (19/7) ν(G) ≈ 2.7143 ν(G)`).
-/

namespace Ryser4

section Rank3Bound

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- A subset `R ⊆ H3` is a valid pair-packing if its edges are pairwise `(v1, v2)`-disjoint
    and each `m ∈ M` receives either 0 or 2 edges of `R` on `m.v3`. -/
private def IsGoodPairPack (M H3 R : HGraph3 α β γ) : Prop :=
  R ⊆ H3 ∧
  (∀ e ∈ R, ∀ f ∈ R, e ≠ f → e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2) ∧
  (∀ m ∈ M, (R.filter (fun e => e.v3 = m.v3)).card = 0 ∨
            (R.filter (fun e => e.v3 = m.v3)).card = 2)

private instance (M H3 R : HGraph3 α β γ) : Decidable (IsGoodPairPack M H3 R) :=
  inferInstanceAs (Decidable (R ⊆ H3 ∧
    (∀ e ∈ R, ∀ f ∈ R, e ≠ f → e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2) ∧
    (∀ m ∈ M, (R.filter (fun e => e.v3 = m.v3)).card = 0 ∨
              (R.filter (fun e => e.v3 = m.v3)).card = 2)))

omit [DecidableEq α] [DecidableEq β] in
private lemma isGoodPairPack_empty (M H3 : HGraph3 α β γ) : IsGoodPairPack M H3 ∅ := by
  refine ⟨Finset.empty_subset _, ?_, ?_⟩
  · intro e he; simp at he
  · intro m _; left; simp

/-- **Lemma 2 (Elementary $r = 3$ Universal Bound):**
    For every finite 3-partite 3-uniform hypergraph `G`, `7 * τ(G) ≤ 19 * ν(G)`. -/
theorem ryser3_elementary_bound (G : HGraph3 α β γ) : 7 * tau3 G ≤ 19 * nu3 G := by
  classical
  obtain ⟨M, hM_sub, hM_match, hM_card⟩ := exists_max_matching3 G
  let k := nu3 G
  -- H3: edges of G meeting M only on part 3
  let H3 : HGraph3 α β γ :=
    G.filter (fun e => e.v1 ∉ M.image Edge3.v1 ∧ e.v2 ∉ M.image Edge3.v2 ∧ e.v3 ∈ M.image Edge3.v3)
  -- Pick a maximum-cardinality valid pair-packing R ⊆ H3
  have hne_pack : (H3.powerset.filter (IsGoodPairPack M H3)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      isGoodPairPack_empty M H3⟩⟩
  obtain ⟨R, hR_mem, hR_max⟩ :=
    Finset.exists_mem_eq_sup (H3.powerset.filter (IsGoodPairPack M H3)) hne_pack Finset.card
  have hR_pack : IsGoodPairPack M H3 R := (Finset.mem_filter.mp hR_mem).2
  have hR_sub_H3 : R ⊆ H3 := hR_pack.1
  have hR_disj12 : ∀ e ∈ R, ∀ f ∈ R, e ≠ f → e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 := hR_pack.2.1
  have hR_fib : ∀ m ∈ M, (R.filter (fun e => e.v3 = m.v3)).card = 0 ∨
      (R.filter (fun e => e.v3 = m.v3)).card = 2 := hR_pack.2.2
  have hR_opt : ∀ R' : HGraph3 α β γ, IsGoodPairPack M H3 R' → R'.card ≤ R.card := by
    intro R' hR'
    rw [← hR_max]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hR'.1, hR'⟩)
  -- S ⊆ M: edges of M with 2 packed edges in R
  let S : HGraph3 α β γ := M.filter (fun m => (R.filter (fun e => e.v3 = m.v3)).card = 2)
  let a2 := S.card
  -- Helper: v3 is injective on M
  have hM_v3_inj : ∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁.v3 = m₂.v3 → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    by_contra hne
    exact (hM_match m₁ hm₁ m₂ hm₂ hne).2.2 heq
  -- R.card = 2 * a2
  have hR_card : R.card = 2 * a2 := by
    have hR_eq : R = S.biUnion (fun m => R.filter (fun e => e.v3 = m.v3)) := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, S]
      constructor
      · intro heR
        have heH3 := hR_sub_H3 heR
        have hv3 : e.v3 ∈ M.image Edge3.v3 := (Finset.mem_filter.mp heH3).2.2.2
        rcases Finset.mem_image.mp hv3 with ⟨m, hmM, hmv3⟩
        refine ⟨m, ⟨hmM, ?_⟩, heR, hmv3.symm⟩
        rcases hR_fib m hmM with h0 | h2
        · have hpos : 0 < (R.filter (fun x => x.v3 = m.v3)).card :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heR, hmv3.symm⟩⟩
          omega
        · exact h2
      · rintro ⟨_, _, heR, _⟩
        exact heR
    have hdisj : Set.PairwiseDisjoint (S : Set (Edge3 α β γ))
        (fun m => R.filter (fun e => e.v3 = m.v3)) := by
      intro m₁ hm₁ m₂ hm₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      exact hne (hM_v3_inj m₁ (Finset.mem_filter.mp hm₁).1 m₂ (Finset.mem_filter.mp hm₂).1
        (h1.symm.trans h2))
    conv_lhs => rw [hR_eq]
    rw [Finset.card_biUnion hdisj]
    calc ∑ m ∈ S, (R.filter (fun e => e.v3 = m.v3)).card
        = ∑ _m ∈ S, 2 := Finset.sum_congr rfl (fun m hm => (Finset.mem_filter.mp hm).2)
      _ = S.card * 2 := by simp
      _ = 2 * a2 := by omega
  -- Remaining edges of H3 disjoint from S on v3 and from R on v1, v2
  let H3_rem : HGraph3 α β γ :=
    H3.filter (fun e => e.v3 ∉ S.image Edge3.v3 ∧ e.v1 ∉ R.image Edge3.v1 ∧ e.v2 ∉ R.image Edge3.v2)
  -- Key maximality property: no two (v1,v2)-disjoint edges in H3_rem share the same v3!
  have hrem_no_pair : ∀ e₁ ∈ H3_rem, ∀ e₂ ∈ H3_rem, e₁.v3 = e₂.v3 → e₁.v1 ≠ e₂.v1 → e₁.v2 ≠ e₂.v2 → False := by
    intro e₁ he₁ e₂ he₂ hv3 hne1 hne2
    have he₁H3 : e₁ ∈ H3 := (Finset.mem_filter.mp he₁).1
    have he₂H3 : e₂ ∈ H3 := (Finset.mem_filter.mp he₂).1
    have he₁P := (Finset.mem_filter.mp he₁).2
    have he₂P := (Finset.mem_filter.mp he₂).2
    have hv3M : e₁.v3 ∈ M.image Edge3.v3 := (Finset.mem_filter.mp he₁H3).2.2.2
    rcases Finset.mem_image.mp hv3M with ⟨m₀, hm₀M, hm₀v3⟩
    have hm₀_notS : m₀ ∉ S := fun h => he₁P.1 (Finset.mem_image.mpr ⟨m₀, h, hm₀v3⟩)
    have hfib0 : (R.filter (fun e => e.v3 = m₀.v3)).card = 0 := by
      rcases hR_fib m₀ hm₀M with h0 | h2
      · exact h0
      · exact (hm₀_notS (Finset.mem_filter.mpr ⟨hm₀M, h2⟩)).elim
    have hne12 : e₁ ≠ e₂ := fun h => hne1 (by rw [h])
    have he₁_notR : e₁ ∉ R := fun h => he₁P.2.1 (Finset.mem_image_of_mem Edge3.v1 h)
    have he₂_notR : e₂ ∉ R := fun h => he₂P.2.1 (Finset.mem_image_of_mem Edge3.v1 h)
    let R' : HGraph3 α β γ := insert e₁ (insert e₂ R)
    have hR'_pack : IsGoodPairPack M H3 R' := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [R', Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact he₁H3
        · exact he₂H3
        · exact hR_sub_H3 hx
      · intro x hx y hy hxy
        simp only [R', Finset.mem_insert] at hx hy
        rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
        · exact (hxy rfl).elim
        · exact ⟨hne1, hne2⟩
        · exact ⟨fun h => he₁P.2.1 (h ▸ Finset.mem_image_of_mem Edge3.v1 hy),
                 fun h => he₁P.2.2 (h ▸ Finset.mem_image_of_mem Edge3.v2 hy)⟩
        · exact ⟨hne1.symm, hne2.symm⟩
        · exact (hxy rfl).elim
        · exact ⟨fun h => he₂P.2.1 (h ▸ Finset.mem_image_of_mem Edge3.v1 hy),
                 fun h => he₂P.2.2 (h ▸ Finset.mem_image_of_mem Edge3.v2 hy)⟩
        · exact ⟨fun h => he₁P.2.1 (h.symm ▸ Finset.mem_image_of_mem Edge3.v1 hx),
                 fun h => he₁P.2.2 (h.symm ▸ Finset.mem_image_of_mem Edge3.v2 hx)⟩
        · exact ⟨fun h => he₂P.2.1 (h.symm ▸ Finset.mem_image_of_mem Edge3.v1 hx),
                 fun h => he₂P.2.2 (h.symm ▸ Finset.mem_image_of_mem Edge3.v2 hx)⟩
        · exact hR_disj12 x hx y hy hxy
      · intro m hmM
        by_cases hm : m = m₀
        · subst hm
          right
          have hfilter_eq : R'.filter (fun e => e.v3 = m.v3) = {e₁, e₂} := by
            ext x
            simp only [R', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | hxR, hxv3⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · have hpos : 0 < (R.filter (fun e => e.v3 = m.v3)).card :=
                  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxR, hxv3⟩⟩
                omega
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hm₀v3.symm⟩
              · exact ⟨Or.inr (Or.inl rfl), hv3.symm.trans hm₀v3.symm⟩
          rw [hfilter_eq, Finset.card_pair hne12]
        · have hmv3_ne : m.v3 ≠ m₀.v3 := fun h => hm (hM_v3_inj m hmM m₀ hm₀M h)
          have hfilter_eq : R'.filter (fun e => e.v3 = m.v3) = R.filter (fun e => e.v3 = m.v3) := by
            ext x
            simp only [R', Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | rfl | hxR, hxv3⟩
              · exact (hmv3_ne (hxv3.symm.trans hm₀v3.symm)).elim
              · exact (hmv3_ne (hxv3.symm.trans (hv3.symm.trans hm₀v3.symm))).elim
              · exact ⟨hxR, hxv3⟩
            · rintro ⟨hxR, hxv3⟩
              exact ⟨Or.inr (Or.inr hxR), hxv3⟩
          rw [hfilter_eq]
          exact hR_fib m hmM
    have hcard_R' : R'.card = R.card + 2 := by
      have h1 : e₁ ∉ insert e₂ R := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hne12, he₁_notR⟩
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem he₂_notR]
    have hle := hR_opt R' hR'_pack
    omega
  -- Project H3_rem to a bipartite graph B on (v1, v2) and apply König's theorem!
  let B : HGraph2 α β := H3_rem.image (fun e => Edge2.mk e.v1 e.v2)
  obtain ⟨NB, hNB_sub, hNB_match, hNB_card⟩ := exists_max_matching2 B
  obtain ⟨CB, hCB_cov, hCB_card⟩ := exists_min_cover2 B
  have hKonig : CB.card ≤ NB.card := by
    rw [hCB_card, hNB_card]
    exact konig_tau2_le_nu2 B
  -- Lift each edge of NB back to an edge of H3_rem
  have hNB_lift_ex : ∀ p ∈ NB, ∃ e ∈ H3_rem, e.v1 = p.v1 ∧ e.v2 = p.v2 := by
    intro p hp
    rcases Finset.mem_image.mp (hNB_sub hp) with ⟨e, he, hpeq⟩
    exact ⟨e, he, congrArg Edge2.v1 hpeq, congrArg Edge2.v2 hpeq⟩
  let liftA : {p // p ∈ NB} → Edge3 α β γ := fun p => Classical.choose (hNB_lift_ex p.1 p.2)
  have hliftA_spec : ∀ p : {p // p ∈ NB},
      liftA p ∈ H3_rem ∧ (liftA p).v1 = p.1.v1 ∧ (liftA p).v2 = p.1.v2 :=
    fun p => Classical.choose_spec (hNB_lift_ex p.1 p.2)
  let Nstar : HGraph3 α β γ := NB.attach.image liftA
  have hNstar_sub : Nstar ⊆ H3_rem := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact (hliftA_spec p).1
  have hNstar_disj12 : ∀ e ∈ Nstar, ∀ f ∈ Nstar, e ≠ f → e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 := by
    intro e he f hf hne
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hf with ⟨q, _, rfl⟩
    have hpq : p.1 ≠ q.1 := fun h => hne (by congr 1; exact Subtype.ext h)
    have hd := hNB_match p.1 p.2 q.1 q.2 hpq
    rw [(hliftA_spec p).2.1, (hliftA_spec q).2.1, (hliftA_spec p).2.2, (hliftA_spec q).2.2]
    exact hd
  have hNstar_card : Nstar.card = NB.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro p q h
    apply Subtype.ext
    ext
    · rw [← (hliftA_spec p).2.1, ← (hliftA_spec q).2.1, h]
    · rw [← (hliftA_spec p).2.2, ← (hliftA_spec q).2.2, h]
  -- By maximality of R, v3 is injective on Nstar!
  have hNstar_v3_inj : ∀ e ∈ Nstar, ∀ f ∈ Nstar, e.v3 = f.v3 → e = f := by
    intro e he f hf hv3
    by_contra hne
    have hd := hNstar_disj12 e he f hf hne
    exact hrem_no_pair e (hNstar_sub he) f (hNstar_sub hf) hv3 hd.1 hd.2
  let a1 := Nstar.card
  -- M1 ⊆ M \ S: edges of M whose v3 appears in Nstar
  let M1 : HGraph3 α β γ := M.filter (fun m => m.v3 ∈ Nstar.image Edge3.v3)
  have hM1_sub_M : M1 ⊆ M := Finset.filter_subset _ _
  have hS_sub_M : S ⊆ M := Finset.filter_subset _ _
  have hM1_disj_S : Disjoint M1 S := by
    rw [Finset.disjoint_left]
    intro m hm1 hmS
    have hv3 : m.v3 ∈ Nstar.image Edge3.v3 := (Finset.mem_filter.mp hm1).2
    rcases Finset.mem_image.mp hv3 with ⟨g, hgN, hgv3⟩
    have hgrem := hNstar_sub hgN
    have hgnotS := (Finset.mem_filter.mp hgrem).2.1
    exact hgnotS (Finset.mem_image.mpr ⟨m, hmS, hgv3.symm⟩)
  have hM1_card : M1.card = a1 := by
    have himg : M1.image Edge3.v3 = Nstar.image Edge3.v3 := by
      ext z
      simp only [Finset.mem_image, M1, Finset.mem_filter]
      constructor
      · rintro ⟨m, ⟨_, hz⟩, rfl⟩
        exact hz
      · rintro ⟨g, hgN, rfl⟩
        have hgH3 : g ∈ H3 := (Finset.mem_filter.mp (hNstar_sub hgN)).1
        have hgv3 : g.v3 ∈ M.image Edge3.v3 := (Finset.mem_filter.mp hgH3).2.2.2
        rcases Finset.mem_image.mp hgv3 with ⟨m, hmM, hmv3⟩
        exact ⟨m, ⟨hmM, ⟨g, hgN, hmv3.symm⟩⟩, hmv3⟩
    have hc1 : (M1.image Edge3.v3).card = M1.card :=
      Finset.card_image_of_injOn (fun x hx y hy h => hM_v3_inj x (hM1_sub_M hx) y (hM1_sub_M hy) h)
    have hc2 : (Nstar.image Edge3.v3).card = Nstar.card :=
      Finset.card_image_of_injOn (fun x hx y hy h => hNstar_v3_inj x hx y hy h)
    rw [← hc1, himg, hc2]
  -- =========================================================================
  -- COVER 1: V1(M) ∪ V2(M) ∪ V3(S) ∪ V12(R) ∪ CB, card ≤ 2*k + a1 + 5*a2
  -- =========================================================================
  let C1 : Cover3 α β γ :=
    ⟨M.image Edge3.v1 ∪ R.image Edge3.v1 ∪ CB.c1,
     M.image Edge3.v2 ∪ R.image Edge3.v2 ∪ CB.c2,
     S.image Edge3.v3⟩
  have hC1_cov : C1.Covers G := by
    intro e heG
    by_cases h1 : e.v1 ∈ M.image Edge3.v1
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
    by_cases h2 : e.v2 ∈ M.image Edge3.v2
    · exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h2)))
    -- Since M is a max matching of G, e must hit M on v3!
    have h3 : e.v3 ∈ M.image Edge3.v3 := by
      by_contra h3
      have he_notM : e ∉ M := fun h => h1 (Finset.mem_image_of_mem Edge3.v1 h)
      have hM'_match : IsMatching3 (insert e M) := by
        intro x hx y hy hxy
        simp only [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hxy rfl).elim
        · exact ⟨fun h => h1 (h ▸ Finset.mem_image_of_mem Edge3.v1 hy),
                 fun h => h2 (h ▸ Finset.mem_image_of_mem Edge3.v2 hy),
                 fun h => h3 (h ▸ Finset.mem_image_of_mem Edge3.v3 hy)⟩
        · exact ⟨fun h => h1 (h.symm ▸ Finset.mem_image_of_mem Edge3.v1 hx),
                 fun h => h2 (h.symm ▸ Finset.mem_image_of_mem Edge3.v2 hx),
                 fun h => h3 (h.symm ▸ Finset.mem_image_of_mem Edge3.v3 hx)⟩
        · exact hM_match x hx y hy hxy
      have hle := le_nu3_of_matching (Finset.insert_subset heG hM_sub) hM'_match
      rw [Finset.card_insert_of_notMem he_notM, hM_card] at hle
      omega
    have heH3 : e ∈ H3 := Finset.mem_filter.mpr ⟨heG, h1, h2, h3⟩
    by_cases h3S : e.v3 ∈ S.image Edge3.v3
    · exact Or.inr (Or.inr h3S)
    by_cases h1R : e.v1 ∈ R.image Edge3.v1
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h1R))
    by_cases h2R : e.v2 ∈ R.image Edge3.v2
    · exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h2R)))
    have herem : e ∈ H3_rem := Finset.mem_filter.mpr ⟨heH3, h3S, h1R, h2R⟩
    rcases hCB_cov ⟨e.v1, e.v2⟩ (Finset.mem_image_of_mem _ herem) with hc1 | hc2
    · exact Or.inl (Finset.mem_union_right _ hc1)
    · exact Or.inr (Or.inl (Finset.mem_union_right _ hc2))
  have hC1_bound : tau3 G ≤ 2 * k + a1 + 5 * a2 := by
    have hle := tau3_le_of_cover hC1_cov
    have hu1 : C1.c1.card ≤ (M.image Edge3.v1).card + (R.image Edge3.v1).card + CB.c1.card := by
      have ha := Finset.card_union_le (M.image Edge3.v1 ∪ R.image Edge3.v1) CB.c1
      have hb := Finset.card_union_le (M.image Edge3.v1) (R.image Edge3.v1)
      dsimp only [C1]
      omega
    have hu2 : C1.c2.card ≤ (M.image Edge3.v2).card + (R.image Edge3.v2).card + CB.c2.card := by
      have ha := Finset.card_union_le (M.image Edge3.v2 ∪ R.image Edge3.v2) CB.c2
      have hb := Finset.card_union_le (M.image Edge3.v2) (R.image Edge3.v2)
      dsimp only [C1]
      omega
    have hm1 : (M.image Edge3.v1).card ≤ M.card := Finset.card_image_le
    have hm2 : (M.image Edge3.v2).card ≤ M.card := Finset.card_image_le
    have hr1 : (R.image Edge3.v1).card ≤ R.card := Finset.card_image_le
    have hr2 : (R.image Edge3.v2).card ≤ R.card := Finset.card_image_le
    have hs3 : (S.image Edge3.v3).card ≤ S.card := Finset.card_image_le
    simp only [Cover3.card, Cover2.card] at hle hKonig
    have hc3 : C1.c3.card = (S.image Edge3.v3).card := rfl
    dsimp only [k, a1, a2]
    omega
  -- =========================================================================
  -- COVER 2: V(M0) ∪ V3(M1 ∪ S) plus ≤ 1 vertex per m ∈ M1, card ≤ 3*k - a1 - 2*a2
  -- =========================================================================
  let M0 : HGraph3 α β γ := M \ (S ∪ M1)
  have hM0_card : M0.card + a1 + a2 = k := by
    have hsub : S ∪ M1 ⊆ M := Finset.union_subset hS_sub_M hM1_sub_M
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hM1_disj_S.symm] at h1
    dsimp only [M0, k, a1, a2]
    omega
  let D : Cover3 α β γ := ⟨M0.image Edge3.v1, M0.image Edge3.v2, M.image Edge3.v3⟩
  let G_rem : HGraph3 α β γ :=
    G.filter (fun e => e.v1 ∉ D.c1 ∧ e.v2 ∉ D.c2 ∧ e.v3 ∉ D.c3)
  -- For each m ∈ M1, extract its unique matched edge g_m ∈ Nstar
  have hM1_g_ex : ∀ m ∈ M1, ∃ g ∈ Nstar, g.v3 = m.v3 := by
    intro m hm
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hm).2 with ⟨g, hgN, hgv3⟩
    exact ⟨g, hgN, hgv3⟩
  -- For each m ∈ M, if an edge e ∈ G_rem misses (m.v1, m.v2) or its paired edges, pick a survivor!
  -- Specifically: every e ∈ G_rem hits BOTH (m.v1, m.v2) AND (g.v1, g.v2) for some m ∈ M1, g ∈ Nstar with g.v3 = m.v3!
  have hGrem_hit : ∀ e ∈ G_rem, ∃ m ∈ M1, ∃ g ∈ Nstar, g.v3 = m.v3 ∧
      (e.v1 = m.v1 ∨ e.v2 = m.v2) ∧ (e.v1 = g.v1 ∨ e.v2 = g.v2) := by
    intro e he
    by_contra hno
    push Not at hno
    have heG : e ∈ G := (Finset.mem_filter.mp he).1
    have heD := (Finset.mem_filter.mp he).2
    -- For every m ∈ M, choose a replacement edge repl(m) ∈ G with v3 = m.v3 disjoint from e and in {m} ∪ R ∪ Nstar
    have hrepl_ex : ∀ m ∈ M, ∃ r ∈ G, r.v3 = m.v3 ∧ Disjoint3 e r ∧
        (r = m ∨ r ∈ R ∨ r ∈ Nstar) := by
      intro m hmM
      have he3 : e.v3 ≠ m.v3 := fun h => heD.2.2 (h ▸ Finset.mem_image_of_mem Edge3.v3 hmM)
      by_cases hmS : m ∈ S
      · -- m has m plus 2 edges in R on m.v3; all 3 are pairwise (v1,v2)-disjoint!
        have hfib2 : (R.filter (fun x => x.v3 = m.v3)).card = 2 := (Finset.mem_filter.mp hmS).2
        obtain ⟨r1, r2, hr12ne, hfib_eq⟩ := Finset.card_eq_two.mp hfib2
        have hr1_mem : r1 ∈ R.filter (fun x => x.v3 = m.v3) := by rw [hfib_eq]; simp
        have hr2_mem : r2 ∈ R.filter (fun x => x.v3 = m.v3) := by rw [hfib_eq]; simp
        have hr1R : r1 ∈ R := (Finset.mem_filter.mp hr1_mem).1
        have hr2R : r2 ∈ R := (Finset.mem_filter.mp hr2_mem).1
        have hr1v3 : r1.v3 = m.v3 := (Finset.mem_filter.mp hr1_mem).2
        have hr2v3 : r2.v3 = m.v3 := (Finset.mem_filter.mp hr2_mem).2
        have hr1G : r1 ∈ G := (Finset.mem_filter.mp (hR_sub_H3 hr1R)).1
        have hr2G : r2 ∈ G := (Finset.mem_filter.mp (hR_sub_H3 hr2R)).1
        have hr1_noM1 : r1.v1 ≠ m.v1 := fun h => (Finset.mem_filter.mp (hR_sub_H3 hr1R)).2.1 (h ▸ Finset.mem_image_of_mem Edge3.v1 hmM)
        have hr1_noM2 : r1.v2 ≠ m.v2 := fun h => (Finset.mem_filter.mp (hR_sub_H3 hr1R)).2.2.1 (h ▸ Finset.mem_image_of_mem Edge3.v2 hmM)
        have hr2_noM1 : r2.v1 ≠ m.v1 := fun h => (Finset.mem_filter.mp (hR_sub_H3 hr2R)).2.1 (h ▸ Finset.mem_image_of_mem Edge3.v1 hmM)
        have hr2_noM2 : r2.v2 ≠ m.v2 := fun h => (Finset.mem_filter.mp (hR_sub_H3 hr2R)).2.2.1 (h ▸ Finset.mem_image_of_mem Edge3.v2 hmM)
        have hr12_d := hR_disj12 r1 hr1R r2 hr2R hr12ne
        -- At least one of m, r1, r2 misses both e.v1 and e.v2!
        by_cases hm_hit : e.v1 = m.v1 ∨ e.v2 = m.v2
        · by_cases hr1_hit : e.v1 = r1.v1 ∨ e.v2 = r1.v2
          · refine ⟨r2, hr2G, hr2v3, ⟨?_, ?_, hr2v3.symm ▸ he3⟩, Or.inr (Or.inl hr2R)⟩
            · rcases hm_hit with h1 | h2 <;> rcases hr1_hit with h3 | h4
              · exact (hr1_noM1 (h3.symm.trans h1)).elim
              · intro h; exact hr2_noM1 (h.symm.trans h1)
              · intro h; exact hr12_d.1 (h3.symm.trans h)
              · exact (hr1_noM2 (h4.symm.trans h2)).elim
            · rcases hm_hit with h1 | h2 <;> rcases hr1_hit with h3 | h4
              · exact (hr1_noM1 (h3.symm.trans h1)).elim
              · intro h; exact hr12_d.2 (h4.symm.trans h)
              · intro h; exact hr2_noM2 (h.symm.trans h2)
              · exact (hr1_noM2 (h4.symm.trans h2)).elim
          · push Not at hr1_hit
            exact ⟨r1, hr1G, hr1v3, ⟨hr1_hit.1, hr1_hit.2, hr1v3.symm ▸ he3⟩, Or.inr (Or.inl hr1R)⟩
        · push Not at hm_hit
          exact ⟨m, hM_sub hmM, rfl, ⟨hm_hit.1, hm_hit.2, he3⟩, Or.inl rfl⟩
      · by_cases hm1 : m ∈ M1
        · obtain ⟨g, hgN, hgv3⟩ := hM1_g_ex m hm1
          have hgG : g ∈ G := (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub hgN)).1).1
          by_cases hm_hit : e.v1 = m.v1 ∨ e.v2 = m.v2
          · have hg_miss := hno m hm1 g hgN hgv3 hm_hit
            exact ⟨g, hgG, hgv3, ⟨hg_miss.1, hg_miss.2, hgv3.symm ▸ he3⟩, Or.inr (Or.inr hgN)⟩
          · push Not at hm_hit
            exact ⟨m, hM_sub hmM, rfl, ⟨hm_hit.1, hm_hit.2, he3⟩, Or.inl rfl⟩
        · -- m ∈ M0: e misses D.c1, D.c2, D.c3
          have hm0 : m ∈ M0 := Finset.mem_sdiff.mpr ⟨hmM, by simp [hmS, hm1]⟩
          exact ⟨m, hM_sub hmM, rfl,
            ⟨fun h => heD.1 (h ▸ Finset.mem_image_of_mem Edge3.v1 hm0),
             fun h => heD.2.1 (h ▸ Finset.mem_image_of_mem Edge3.v2 hm0), he3⟩, Or.inl rfl⟩
    let repl : {m // m ∈ M} → Edge3 α β γ := fun m => Classical.choose (hrepl_ex m.1 m.2)
    have hrepl_spec : ∀ m : {m // m ∈ M},
        repl m ∈ G ∧ (repl m).v3 = m.1.v3 ∧ Disjoint3 e (repl m) ∧
        (repl m = m.1 ∨ repl m ∈ R ∨ repl m ∈ Nstar) :=
      fun m => Classical.choose_spec (hrepl_ex m.1 m.2)
    let M' : HGraph3 α β γ := M.attach.image repl
    have hM'_card : M'.card = M.card := by
      rw [Finset.card_image_of_injective, Finset.card_attach]
      intro m₁ m₂ h
      apply Subtype.ext
      apply hM_v3_inj m₁.1 m₁.2 m₂.1 m₂.2
      rw [← (hrepl_spec m₁).2.1, ← (hrepl_spec m₂).2.1, h]
    have hM'_match : IsMatching3 M' := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨m₂, _, rfl⟩
      have hmne : m₁.1 ≠ m₂.1 := fun h => hxy (by congr 1; exact Subtype.ext h)
      have hv3ne : (repl m₁).v3 ≠ (repl m₂).v3 := by
        rw [(hrepl_spec m₁).2.1, (hrepl_spec m₂).2.1]
        exact (hM_match m₁.1 m₁.2 m₂.1 m₂.2 hmne).2.2
      refine ⟨?_, ?_, hv3ne⟩
      · -- v1 disjoint
        rcases (hrepl_spec m₁).2.2.2 with h1 | h1 | h1 <;>
        rcases (hrepl_spec m₂).2.2.2 with h2 | h2 | h2
        · rw [h1, h2]; exact (hM_match m₁.1 m₁.2 m₂.1 m₂.2 hmne).1
        · rw [h1]; exact fun h => (Finset.mem_filter.mp (hR_sub_H3 h2)).2.1 (h.symm ▸ Finset.mem_image_of_mem Edge3.v1 m₁.2)
        · rw [h1]; exact fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h2)).1).2.1 (h.symm ▸ Finset.mem_image_of_mem Edge3.v1 m₁.2)
        · rw [h2]; exact fun h => (Finset.mem_filter.mp (hR_sub_H3 h1)).2.1 (h ▸ Finset.mem_image_of_mem Edge3.v1 m₂.2)
        · exact (hR_disj12 _ h1 _ h2 hxy).1
        · exact fun h => (Finset.mem_filter.mp (hNstar_sub h2)).2.2.1 (h.symm ▸ Finset.mem_image_of_mem Edge3.v1 h1)
        · rw [h2]; exact fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h1)).1).2.1 (h ▸ Finset.mem_image_of_mem Edge3.v1 m₂.2)
        · exact fun h => (Finset.mem_filter.mp (hNstar_sub h1)).2.2.1 (h ▸ Finset.mem_image_of_mem Edge3.v1 h2)
        · exact (hNstar_disj12 _ h1 _ h2 hxy).1
      · -- v2 disjoint
        rcases (hrepl_spec m₁).2.2.2 with h1 | h1 | h1 <;>
        rcases (hrepl_spec m₂).2.2.2 with h2 | h2 | h2
        · rw [h1, h2]; exact (hM_match m₁.1 m₁.2 m₂.1 m₂.2 hmne).2.1
        · rw [h1]; exact fun h => (Finset.mem_filter.mp (hR_sub_H3 h2)).2.2.1 (h.symm ▸ Finset.mem_image_of_mem Edge3.v2 m₁.2)
        · rw [h1]; exact fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h2)).1).2.2.1 (h.symm ▸ Finset.mem_image_of_mem Edge3.v2 m₁.2)
        · rw [h2]; exact fun h => (Finset.mem_filter.mp (hR_sub_H3 h1)).2.2.1 (h ▸ Finset.mem_image_of_mem Edge3.v2 m₂.2)
        · exact (hR_disj12 _ h1 _ h2 hxy).2
        · exact fun h => (Finset.mem_filter.mp (hNstar_sub h2)).2.2.2 (h.symm ▸ Finset.mem_image_of_mem Edge3.v2 h1)
        · rw [h2]; exact fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub h1)).1).2.2.1 (h ▸ Finset.mem_image_of_mem Edge3.v2 m₂.2)
        · exact fun h => (Finset.mem_filter.mp (hNstar_sub h1)).2.2.2 (h ▸ Finset.mem_image_of_mem Edge3.v2 h2)
        · exact (hNstar_disj12 _ h1 _ h2 hxy).2
    have he_notM' : e ∉ M' := by
      intro h
      rcases Finset.mem_image.mp h with ⟨m, _, hm⟩
      exact (hrepl_spec m).2.2.1.1 (by rw [hm])
    have hM''_sub : insert e M' ⊆ G := by
      refine Finset.insert_subset heG ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      exact (hrepl_spec m).1
    have hM''_match : IsMatching3 (insert e M') := by
      intro x hx y hy hxy
      simp only [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩; exact (hrepl_spec m).2.2.1
      · rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
        have hd := (hrepl_spec m).2.2.1
        exact ⟨hd.1.symm, hd.2.1.symm, hd.2.2.symm⟩
      · exact hM'_match x hx y hy hxy
    have hle := le_nu3_of_matching hM''_sub hM''_match
    rw [Finset.card_insert_of_notMem he_notM', hM'_card, hM_card] at hle
    omega
  -- Now for each m ∈ M1, define its local slice Hm and show tau3 Hm ≤ 1!
  let gOf : {m // m ∈ M1} → Edge3 α β γ := fun m => Classical.choose (hM1_g_ex m.1 m.2)
  have hgOf_spec : ∀ m : {m // m ∈ M1}, gOf m ∈ Nstar ∧ (gOf m).v3 = m.1.v3 :=
    fun m => Classical.choose_spec (hM1_g_ex m.1 m.2)
  let slice : {m // m ∈ M1} → HGraph3 α β γ := fun m =>
    G_rem.filter (fun e => (e.v1 = m.1.v1 ∨ e.v2 = m.1.v2) ∧
                           (e.v1 = (gOf m).v1 ∨ e.v2 = (gOf m).v2))
  have hslice_tau1 : ∀ m : {m // m ∈ M1}, ∃ C : Cover3 α β γ, C.Covers (slice m) ∧ C.card ≤ 1 := by
    intro m
    let g := gOf m
    have hgN : g ∈ Nstar := (hgOf_spec m).1
    have hgm1 : g.v1 ≠ m.1.v1 := fun h =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub hgN)).1).2.1
        (h ▸ Finset.mem_image_of_mem Edge3.v1 (hM1_sub_M m.2))
    have hgm2 : g.v2 ≠ m.1.v2 := fun h =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub hgN)).1).2.2.1
        (h ▸ Finset.mem_image_of_mem Edge3.v2 (hM1_sub_M m.2))
    -- Every e ∈ slice m has (e.v1 = m.v1 ∧ e.v2 = g.v2) ∨ (e.v1 = g.v1 ∧ e.v2 = m.v2)
    have hpat : ∀ e ∈ slice m, (e.v1 = m.1.v1 ∧ e.v2 = g.v2) ∨ (e.v1 = g.v1 ∧ e.v2 = m.1.v2) := by
      intro e he
      have hp := (Finset.mem_filter.mp he).2
      rcases hp.1 with h1 | h2 <;> rcases hp.2 with h3 | h4
      · exact (hgm1 (h3.symm.trans h1)).elim
      · exact Or.inl ⟨h1, h4⟩
      · exact Or.inr ⟨h3, h2⟩
      · exact (hgm2 (h4.symm.trans h2)).elim
    -- slice m is intersecting!
    have hint : ∀ f1 ∈ slice m, ∀ f2 ∈ slice m, f1.v1 = f2.v1 ∨ f1.v2 = f2.v2 ∨ f1.v3 = f2.v3 := by
      intro f1 hf1 f2 hf2
      by_contra hdisj
      push Not at hdisj
      have hf1_rem := (Finset.mem_filter.mp hf1).1
      have hf2_rem := (Finset.mem_filter.mp hf2).1
      have hf1G := (Finset.mem_filter.mp hf1_rem).1
      have hf2G := (Finset.mem_filter.mp hf2_rem).1
      -- f1, f2 are disjoint from every m' ∈ M.erase m.1!
      have hdisj_M : ∀ f ∈ slice m, ∀ m' ∈ M.erase m.1, Disjoint3 f m' := by
        intro f hf m' hm'
        have hm'M : m' ∈ M := Finset.mem_of_mem_erase hm'
        have hm'ne : m' ≠ m.1 := Finset.ne_of_mem_erase hm'
        have hf_rem := (Finset.mem_filter.mp hf).1
        have hf3 : f.v3 ≠ m'.v3 := fun h =>
          (Finset.mem_filter.mp hf_rem).2.2.2 (h ▸ Finset.mem_image_of_mem Edge3.v3 hm'M)
        have hdm := hM_match m.1 (hM1_sub_M m.2) m' hm'M hm'ne.symm
        have hdg1 : g.v1 ≠ m'.v1 := fun h =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub hgN)).1).2.1
            (h ▸ Finset.mem_image_of_mem Edge3.v1 hm'M)
        have hdg2 : g.v2 ≠ m'.v2 := fun h =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (hNstar_sub hgN)).1).2.2.1
            (h ▸ Finset.mem_image_of_mem Edge3.v2 hm'M)
        rcases hpat f hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1.symm ▸ hdm.1, h2.symm ▸ hdg2, hf3⟩
        · exact ⟨h1.symm ▸ hdg1, h2.symm ▸ hdm.2.1, hf3⟩
      let M' : HGraph3 α β γ := insert f1 (insert f2 (M.erase m.1))
      have hf1_not : f1 ∉ M.erase m.1 := fun h => (hdisj_M f1 hf1 f1 h).1 rfl
      have hf2_not : f2 ∉ M.erase m.1 := fun h => (hdisj_M f2 hf2 f2 h).1 rfl
      have hf12_ne : f1 ≠ f2 := fun h => hdisj.1 (by rw [h])
      have hM'_sub : M' ⊆ G :=
        Finset.insert_subset hf1G (Finset.insert_subset hf2G ((Finset.erase_subset _ _).trans hM_sub))
      have hM'_match : IsMatching3 M' := by
        intro x hx y hy hxy
        simp only [M', Finset.mem_insert] at hx hy
        rcases hx with hx1 | hx2 | hx <;> rcases hy with hy1 | hy2 | hy
        · exact (hxy (hx1.trans hy1.symm)).elim
        · rw [hx1, hy2]; exact ⟨hdisj.1, hdisj.2.1, hdisj.2.2⟩
        · rw [hx1]; exact hdisj_M f1 hf1 y hy
        · rw [hx2, hy1]; exact ⟨hdisj.1.symm, hdisj.2.1.symm, hdisj.2.2.symm⟩
        · exact (hxy (hx2.trans hy2.symm)).elim
        · rw [hx2]; exact hdisj_M f2 hf2 y hy
        · rw [hy1]; have hd := hdisj_M f1 hf1 x hx; exact ⟨hd.1.symm, hd.2.1.symm, hd.2.2.symm⟩
        · rw [hy2]; have hd := hdisj_M f2 hf2 x hx; exact ⟨hd.1.symm, hd.2.1.symm, hd.2.2.symm⟩
        · exact hM_match x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have hcard_M' : M'.card = M.card + 1 := by
        have h1 : f1 ∉ insert f2 (M.erase m.1) := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hf12_ne, hf1_not⟩
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hf2_not,
            Finset.card_erase_of_mem (hM1_sub_M m.2)]
        have hpos : 0 < M.card := Finset.card_pos.mpr ⟨m.1, hM1_sub_M m.2⟩
        omega
      have hle := le_nu3_of_matching hM'_sub hM'_match
      rw [hcard_M', hM_card] at hle
      omega
    -- Now produce a 1-cover of slice m!
    by_cases hA : ∀ e ∈ slice m, e.v1 = m.1.v1
    · exact ⟨⟨{m.1.v1}, ∅, ∅⟩, fun e he => Or.inl (Finset.mem_singleton.mpr (hA e he)),
        by simp [Cover3.card]⟩
    by_cases hB : ∀ e ∈ slice m, e.v1 = g.v1
    · exact ⟨⟨{g.v1}, ∅, ∅⟩, fun e he => Or.inl (Finset.mem_singleton.mpr (hB e he)),
        by simp [Cover3.card]⟩
    push Not at hA hB
    rcases hA with ⟨f2, hf2, hf2_ne⟩
    rcases hB with ⟨f1, hf1, hf1_ne⟩
    have hf1_p : f1.v1 = m.1.v1 ∧ f1.v2 = g.v2 := by
      rcases hpat f1 hf1 with h | h; exact h; exact (hf1_ne h.1).elim
    have hf2_p : f2.v1 = g.v1 ∧ f2.v2 = m.1.v2 := by
      rcases hpat f2 hf2 with h | h; exact (hf2_ne h.1).elim; exact h
    have hz3 : f1.v3 = f2.v3 := by
      rcases hint f1 hf1 f2 hf2 with h | h | h
      · exact (hgm1 (hf2_p.1.symm.trans (h.symm.trans hf1_p.1))).elim
      · exact (hgm2 (hf1_p.2.symm.trans (h.trans hf2_p.2))).elim
      · exact h
    refine ⟨⟨∅, ∅, {f1.v3}⟩, ?_, by simp [Cover3.card]⟩
    intro e he
    right; right
    rw [Finset.mem_singleton]
    rcases hpat e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hint e he f2 hf2 with h | h | h
      · exact (hgm1 (hf2_p.1.symm.trans (h.symm.trans h1))).elim
      · exact (hgm2 (h2.symm.trans (h.trans hf2_p.2))).elim
      · exact h.trans hz3.symm
    · rcases hint e he f1 hf1 with h | h | h
      · exact (hgm1 (h1.symm.trans (h.trans hf1_p.1))).elim
      · exact (hgm2 (hf1_p.2.symm.trans (h.symm.trans h2))).elim
      · exact h
  -- Assemble Cover 2 by taking the union of D and all slice covers over m ∈ M1
  let cOf : {m // m ∈ M1} → Cover3 α β γ := fun m => Classical.choose (hslice_tau1 m)
  have hcOf_spec : ∀ m : {m // m ∈ M1}, (cOf m).Covers (slice m) ∧ (cOf m).card ≤ 1 :=
    fun m => Classical.choose_spec (hslice_tau1 m)
  let C_slices : Cover3 α β γ :=
    ⟨M1.attach.biUnion (fun m => (cOf m).c1),
     M1.attach.biUnion (fun m => (cOf m).c2),
     M1.attach.biUnion (fun m => (cOf m).c3)⟩
  have hC_slices_card : C_slices.card ≤ a1 := by
    have h1 : C_slices.c1.card ≤ ∑ m ∈ M1.attach, (cOf m).c1.card := Finset.card_biUnion_le
    have h2 : C_slices.c2.card ≤ ∑ m ∈ M1.attach, (cOf m).c2.card := Finset.card_biUnion_le
    have h3 : C_slices.c3.card ≤ ∑ m ∈ M1.attach, (cOf m).c3.card := Finset.card_biUnion_le
    have hsum : (∑ m ∈ M1.attach, (cOf m).c1.card) +
        (∑ m ∈ M1.attach, (cOf m).c2.card) +
        (∑ m ∈ M1.attach, (cOf m).c3.card) ≤ M1.attach.card := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc ∑ m ∈ M1.attach, ((cOf m).c1.card + (cOf m).c2.card + (cOf m).c3.card)
          ≤ ∑ _m ∈ M1.attach, 1 := Finset.sum_le_sum (fun m _ => (hcOf_spec m).2)
        _ = M1.attach.card := by simp
    rw [Finset.card_attach, hM1_card] at hsum
    simp only [Cover3.card] at hsum ⊢
    omega
  let C2 : Cover3 α β γ := D.union C_slices
  have hC2_cov : C2.Covers G := by
    intro e heG
    by_cases h1 : e.v1 ∈ D.c1
    · exact Or.inl (Finset.mem_union_left _ h1)
    by_cases h2 : e.v2 ∈ D.c2
    · exact Or.inr (Or.inl (Finset.mem_union_left _ h2))
    by_cases h3 : e.v3 ∈ D.c3
    · exact Or.inr (Or.inr (Finset.mem_union_left _ h3))
    have herem : e ∈ G_rem := Finset.mem_filter.mpr ⟨heG, h1, h2, h3⟩
    obtain ⟨m, hm1, g, hgN, hgv3, hhitM, hhitG⟩ := hGrem_hit e herem
    have hgeq : g = gOf ⟨m, hm1⟩ := hNstar_v3_inj g hgN (gOf ⟨m, hm1⟩) (hgOf_spec ⟨m, hm1⟩).1
      (hgv3.trans (hgOf_spec ⟨m, hm1⟩).2.symm)
    have heslice : e ∈ slice ⟨m, hm1⟩ :=
      Finset.mem_filter.mpr ⟨herem, hhitM, hgeq ▸ hhitG⟩
    rcases (hcOf_spec ⟨m, hm1⟩).1 e heslice with hc1 | hc2 | hc3
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨m, hm1⟩, Finset.mem_attach _ _, hc1⟩))
    · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨m, hm1⟩, Finset.mem_attach _ _, hc2⟩)))
    · exact Or.inr (Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨m, hm1⟩, Finset.mem_attach _ _, hc3⟩)))
  have hC2_bound : tau3 G + a1 + 2 * a2 ≤ 3 * k := by
    have hle := tau3_le_of_cover hC2_cov
    have hu : C2.card ≤ D.card + C_slices.card := Cover3.card_union_le D C_slices
    have hD_card : D.card ≤ 2 * M0.card + M.card := by
      have hd1 : (M0.image Edge3.v1).card ≤ M0.card := Finset.card_image_le
      have hd2 : (M0.image Edge3.v2).card ≤ M0.card := Finset.card_image_le
      have hd3 : (M.image Edge3.v3).card ≤ M.card := Finset.card_image_le
      simp only [Cover3.card, D]
      omega
    omega
  -- Final exact rational combination: 2 * C1 + 5 * C2 ≤ 19 * k - 3 * a1 ≤ 19 * k!
  omega

end Rank3Bound

end Ryser4
