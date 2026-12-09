import Ryser4.OnePairLocal

/-!
# The $\frac{8}{3}p$ Residual Hypergraph Theorem (Lemma 5)

Given a finite family of `p` pairs of disjoint triples `{(Aᵢ, Bᵢ) : i ∈ I}` with union sets
`U_c = ⋃_{i ∈ I} {a_{i,c}, b_{i,c}}` (`c ∈ {1, 2, 3}`), suppose a finite 4-partite 4-uniform
hypergraph `H` is contained in `⋃_{i ∈ I} Hᵢ`, where each slice `Hᵢ` hits both `Aᵢ` and `Bᵢ`
and satisfies `CoreIntersect` with respect to `(Aᵢ, Bᵢ, U₁, U₂, U₃)`.
Then `3 * tau4 H ≤ 8 * I.card` (i.e. `τ(H) ≤ (8/3) p`).
-/

namespace Ryser4

section ResidualBound

variable {ι α β γ δ : Type*}
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- **Lemma 5 ($\frac{8}{3}p$ Residual Theorem):**
    Under the slice decomposition `H ⊆ I.biUnion H_i` with `CoreIntersect` on each slice,
    `3 * τ(H) ≤ 8 * |I|`. -/
theorem residual_eight_thirds
    (I : Finset ι)
    (a1 b1 : ι → α) (a2 b2 : ι → β) (a3 b3 : ι → γ)
    (H : HGraph4 α β γ δ)
    (Hi : ι → HGraph4 α β γ δ)
    (hsub : H ⊆ I.biUnion Hi)
    (h1 : ∀ i ∈ I, a1 i ≠ b1 i)
    (h2 : ∀ i ∈ I, a2 i ≠ b2 i)
    (h3 : ∀ i ∈ I, a3 i ≠ b3 i)
    (hHit : ∀ i ∈ I, ∀ e ∈ Hi i, HitsTriple (a1 i) (a2 i) (a3 i) e ∧ HitsTriple (b1 i) (b2 i) (b3 i) e)
    (hCore : ∀ i ∈ I, CoreIntersect (a1 i) (b1 i) (a2 i) (b2 i) (a3 i) (b3 i)
      (I.image a1 ∪ I.image b1) (I.image a2 ∪ I.image b2) (I.image a3 ∪ I.image b3) (Hi i)) :
    3 * tau4 H ≤ 8 * I.card := by
  classical
  let U1 : Finset α := I.image a1 ∪ I.image b1
  let U2 : Finset β := I.image a2 ∪ I.image b2
  let U3 : Finset γ := I.image a3 ∪ I.image b3
  have hU1_card : U1.card ≤ 2 * I.card := by
    have hu := Finset.card_union_le (I.image a1) (I.image b1)
    have ha : (I.image a1).card ≤ I.card := Finset.card_image_le
    have hb : (I.image b1).card ≤ I.card := Finset.card_image_le
    dsimp only [U1]; omega
  have hU2_card : U2.card ≤ 2 * I.card := by
    have hu := Finset.card_union_le (I.image a2) (I.image b2)
    have ha : (I.image a2).card ≤ I.card := Finset.card_image_le
    have hb : (I.image b2).card ≤ I.card := Finset.card_image_le
    dsimp only [U2]; omega
  have hU3_card : U3.card ≤ 2 * I.card := by
    have hu := Finset.card_union_le (I.image a3) (I.image b3)
    have ha : (I.image a3).card ≤ I.card := Finset.card_image_le
    have hb : (I.image b3).card ≤ I.card := Finset.card_image_le
    dsimp only [U3]; omega
  let S3 : Finset ι := I.filter (fun i => 3 ≤ tau4 (Hi i))
  let S2 : Finset ι := I.filter (fun i => ¬ (3 ≤ tau4 (Hi i)))
  have hS_disj : Disjoint S3 S2 := by
    rw [Finset.disjoint_left]
    intro i hi3 hi2
    exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi3).2
  have hS_union : S3 ∪ S2 = I := by
    ext i; simp only [S3, S2, Finset.mem_union, Finset.mem_filter]; tauto
  have hS_card : S3.card + S2.card = I.card := by
    rw [← Finset.card_union_of_disjoint hS_disj, hS_union]
  -- =========================================================================
  -- COVER A: union of optimal covers of Hi i => tau4 H ≤ 3*S3.card + 2*S2.card
  -- =========================================================================
  have hCovA : tau4 H ≤ 3 * S3.card + 2 * S2.card := by
    have h1' : tau4 H ≤ ∑ i ∈ I, tau4 (Hi i) :=
      le_trans (tau4_mono hsub) (tau4_biUnion_le I Hi)
    rw [← hS_union, Finset.sum_union hS_disj] at h1'
    have hsum3 : ∑ i ∈ S3, tau4 (Hi i) ≤ 3 * S3.card := by
      calc ∑ i ∈ S3, tau4 (Hi i)
          ≤ ∑ _i ∈ S3, 3 := Finset.sum_le_sum (fun i hi =>
              tau4_le_three_of_hitsTriple (fun e he => (hHit i (Finset.mem_filter.mp hi).1 e he).1))
        _ = S3.card * 3 := by simp
        _ = 3 * S3.card := by omega
    have hsum2 : ∑ i ∈ S2, tau4 (Hi i) ≤ 2 * S2.card := by
      calc ∑ i ∈ S2, tau4 (Hi i)
          ≤ ∑ _i ∈ S2, 2 := Finset.sum_le_sum (fun i hi => by
              have := (Finset.mem_filter.mp hi).2; omega)
        _ = S2.card * 2 := by simp
        _ = 2 * S2.card := by omega
    omega
  -- =========================================================================
  -- COVERS B1, B2, B3: take Uc plus optimal covers of Lc(i) for i ∈ I
  -- =========================================================================
  let L1 : ι → HGraph4 α β γ δ := fun i => (Hi i).filter (fun e => e.v1 ∉ U1)
  let L2 : ι → HGraph4 α β γ δ := fun i => (Hi i).filter (fun e => e.v2 ∉ U2)
  let L3 : ι → HGraph4 α β γ δ := fun i => (Hi i).filter (fun e => e.v3 ∉ U3)
  have hCovB1 : tau4 H ≤ U1.card + ∑ i ∈ I, tau4 (L1 i) := by
    obtain ⟨CL, hCL_cov, hCL_card⟩ := exists_min_cover4 (I.biUnion L1)
    let C : Cover4 α β γ δ := (⟨U1, ∅, ∅, ∅⟩ : Cover4 α β γ δ).union CL
    have hC_cov : C.Covers H := by
      intro e he
      by_cases h1U : e.v1 ∈ U1
      · exact Or.inl (Finset.mem_union_left _ h1U)
      · rcases Finset.mem_biUnion.mp (hsub he) with ⟨i, hiI, hei⟩
        have heL : e ∈ I.biUnion L1 :=
          Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_filter.mpr ⟨hei, h1U⟩⟩
        rcases hCL_cov e heL with h | h | h | h
        · exact Or.inl (Finset.mem_union_right _ h)
        · exact Or.inr (Or.inl (Finset.mem_union_right _ h))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ h)))
    have hle := tau4_le_of_cover hC_cov
    have hu : C.card ≤ U1.card + CL.card := by
      have h := Cover4.card_union_le (⟨U1, ∅, ∅, ∅⟩ : Cover4 α β γ δ) CL
      have h0 : (⟨U1, ∅, ∅, ∅⟩ : Cover4 α β γ δ).card = U1.card := by simp [Cover4.card]
      dsimp only [C]; omega
    have hbi := tau4_biUnion_le I L1
    omega
  have hCovB2 : tau4 H ≤ U2.card + ∑ i ∈ I, tau4 (L2 i) := by
    obtain ⟨CL, hCL_cov, hCL_card⟩ := exists_min_cover4 (I.biUnion L2)
    let C : Cover4 α β γ δ := (⟨∅, U2, ∅, ∅⟩ : Cover4 α β γ δ).union CL
    have hC_cov : C.Covers H := by
      intro e he
      by_cases h2U : e.v2 ∈ U2
      · exact Or.inr (Or.inl (Finset.mem_union_left _ h2U))
      · rcases Finset.mem_biUnion.mp (hsub he) with ⟨i, hiI, hei⟩
        have heL : e ∈ I.biUnion L2 :=
          Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_filter.mpr ⟨hei, h2U⟩⟩
        rcases hCL_cov e heL with h | h | h | h
        · exact Or.inl (Finset.mem_union_right _ h)
        · exact Or.inr (Or.inl (Finset.mem_union_right _ h))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ h)))
    have hle := tau4_le_of_cover hC_cov
    have hu : C.card ≤ U2.card + CL.card := by
      have h := Cover4.card_union_le (⟨∅, U2, ∅, ∅⟩ : Cover4 α β γ δ) CL
      have h0 : (⟨∅, U2, ∅, ∅⟩ : Cover4 α β γ δ).card = U2.card := by simp [Cover4.card]
      dsimp only [C]; omega
    have hbi := tau4_biUnion_le I L2
    omega
  have hCovB3 : tau4 H ≤ U3.card + ∑ i ∈ I, tau4 (L3 i) := by
    obtain ⟨CL, hCL_cov, hCL_card⟩ := exists_min_cover4 (I.biUnion L3)
    let C : Cover4 α β γ δ := (⟨∅, ∅, U3, ∅⟩ : Cover4 α β γ δ).union CL
    have hC_cov : C.Covers H := by
      intro e he
      by_cases h3U : e.v3 ∈ U3
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h3U)))
      · rcases Finset.mem_biUnion.mp (hsub he) with ⟨i, hiI, hei⟩
        have heL : e ∈ I.biUnion L3 :=
          Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_filter.mpr ⟨hei, h3U⟩⟩
        rcases hCL_cov e heL with h | h | h | h
        · exact Or.inl (Finset.mem_union_right _ h)
        · exact Or.inr (Or.inl (Finset.mem_union_right _ h))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ h)))
    have hle := tau4_le_of_cover hC_cov
    have hu : C.card ≤ U3.card + CL.card := by
      have h := Cover4.card_union_le (⟨∅, ∅, U3, ∅⟩ : Cover4 α β γ δ) CL
      have h0 : (⟨∅, ∅, U3, ∅⟩ : Cover4 α β γ δ).card = U3.card := by simp [Cover4.card]
      dsimp only [C]; omega
    have hbi := tau4_biUnion_le I L3
    omega
  -- Sum the three leakage bounds using Lemma 4(a) on S3 and Lemma 4(b) on S2!
  have hsumL :
      (∑ i ∈ I, tau4 (L1 i)) + (∑ i ∈ I, tau4 (L2 i)) + (∑ i ∈ I, tau4 (L3 i)) ≤
      S3.card + 4 * S2.card := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hS_union, Finset.sum_union hS_disj]
    have h3s : ∑ i ∈ S3, (tau4 (L1 i) + tau4 (L2 i) + tau4 (L3 i)) ≤ S3.card := by
      calc ∑ i ∈ S3, (tau4 (L1 i) + tau4 (L2 i) + tau4 (L3 i))
          ≤ ∑ _i ∈ S3, 1 := Finset.sum_le_sum (fun i hi => by
              have hiI := (Finset.mem_filter.mp hi).1
              have htau3 := (Finset.mem_filter.mp hi).2
              exact one_pair_local_tau3
                (Finset.mem_union_left _ (Finset.mem_image_of_mem a1 hiI))
                (Finset.mem_union_right _ (Finset.mem_image_of_mem b1 hiI))
                (Finset.mem_union_left _ (Finset.mem_image_of_mem a2 hiI))
                (Finset.mem_union_right _ (Finset.mem_image_of_mem b2 hiI))
                (Finset.mem_union_left _ (Finset.mem_image_of_mem a3 hiI))
                (Finset.mem_union_right _ (Finset.mem_image_of_mem b3 hiI))
                (h1 i hiI) (h2 i hiI) (h3 i hiI) (hHit i hiI) (hCore i hiI) htau3)
        _ = S3.card := by simp
    have h2s : ∑ i ∈ S2, (tau4 (L1 i) + tau4 (L2 i) + tau4 (L3 i)) ≤ 4 * S2.card := by
      calc ∑ i ∈ S2, (tau4 (L1 i) + tau4 (L2 i) + tau4 (L3 i))
          ≤ ∑ _i ∈ S2, 4 := Finset.sum_le_sum (fun i hi => by
              have hiI := (Finset.mem_filter.mp hi).1
              exact one_pair_local_general
                (Finset.mem_union_left _ (Finset.mem_image_of_mem a1 hiI))
                (Finset.mem_union_right _ (Finset.mem_image_of_mem b1 hiI))
                (Finset.mem_union_left _ (Finset.mem_image_of_mem a2 hiI))
                (Finset.mem_union_right _ (Finset.mem_image_of_mem b2 hiI))
                (Finset.mem_union_left _ (Finset.mem_image_of_mem a3 hiI))
                (Finset.mem_union_right _ (Finset.mem_image_of_mem b3 hiI))
                (h1 i hiI) (h2 i hiI) (h3 i hiI) (hHit i hiI) (hCore i hiI))
        _ = S2.card * 4 := by simp
        _ = 4 * S2.card := by omega
    omega
  -- Exact rational combination: 3 * CovA + (CovB1 + CovB2 + CovB3) ≤ 16 * I.card => 3 * tau4 H ≤ 8 * I.card!
  omega

end ResidualBound

end Ryser4
