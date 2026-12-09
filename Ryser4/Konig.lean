import Ryser4.Defs
import Mathlib.Combinatorics.Hall.Finite

/-!
# König's Theorem for Finite Bipartite Graphs

We prove König's theorem (`tau2 B ≤ nu2 B`, and hence `tau2 B = nu2 B`) for any finite
2-partite 2-uniform hypergraph `B : HGraph2 α β`, derived cleanly from Mathlib's finite
Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`).
-/

namespace Ryser4

/-- König's theorem: in every finite bipartite graph, `τ(B) ≤ ν(B)`. -/
theorem konig_tau2_le_nu2 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : HGraph2 α β) : tau2 B ≤ nu2 B := by
  obtain ⟨C, hC_cov, hC_card⟩ := exists_min_cover2 B
  have hmin : ∀ C' : Cover2 α β, C'.Covers B → C.card ≤ C'.card := by
    intro C' hC'
    rw [hC_card]
    exact tau2_le_of_cover hC'
  -- Neighborhood of a ∈ C.c1 outside C.c2
  let N1 : {a // a ∈ C.c1} → Finset β := fun a =>
    (B.filter (fun e => e.v1 = a.1 ∧ e.v2 ∉ C.c2)).image Edge2.v2
  -- Verify Hall's condition on C.c1
  have hHall1 : ∀ S : Finset {a // a ∈ C.c1}, S.card ≤ (S.biUnion N1).card := by
    intro S
    let Sα : Finset α := S.image Subtype.val
    let Tβ : Finset β := S.biUnion N1
    let C' : Cover2 α β := ⟨C.c1 \ Sα, C.c2 ∪ Tβ⟩
    have hC'_cov : C'.Covers B := by
      intro e he
      by_cases h2 : e.v2 ∈ C.c2
      · exact Or.inr (Finset.mem_union_left _ h2)
      · have h1 : e.v1 ∈ C.c1 := by
          rcases hC_cov e he with h | h
          · exact h
          · exact (h2 h).elim
        by_cases hS : e.v1 ∈ Sα
        · right
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          rcases Finset.mem_image.mp hS with ⟨a, haS, haeq⟩
          refine ⟨a, haS, ?_⟩
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, haeq.symm, h2⟩, rfl⟩
        · left
          exact Finset.mem_sdiff.mpr ⟨h1, hS⟩
    have hle := hmin C' hC'_cov
    have hSsub : Sα ⊆ C.c1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact a.2
    have hScard : Sα.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    have hsdiff : (C.c1 \ Sα).card + Sα.card = C.c1.card := Finset.card_sdiff_add_card_eq_card hSsub
    have hunion : (C.c2 ∪ Tβ).card ≤ C.c2.card + Tβ.card := Finset.card_union_le _ _
    simp only [Cover2.card, C'] at hle
    change S.card ≤ Tβ.card
    omega
  obtain ⟨f1, hf1_inj, hf1_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' N1).mp hHall1
  -- Neighborhood of b ∈ C.c2 outside C.c1
  let N2 : {b // b ∈ C.c2} → Finset α := fun b =>
    (B.filter (fun e => e.v2 = b.1 ∧ e.v1 ∉ C.c1)).image Edge2.v1
  -- Verify Hall's condition on C.c2
  have hHall2 : ∀ S : Finset {b // b ∈ C.c2}, S.card ≤ (S.biUnion N2).card := by
    intro S
    let Sβ : Finset β := S.image Subtype.val
    let Tα : Finset α := S.biUnion N2
    let C' : Cover2 α β := ⟨C.c1 ∪ Tα, C.c2 \ Sβ⟩
    have hC'_cov : C'.Covers B := by
      intro e he
      by_cases h1 : e.v1 ∈ C.c1
      · exact Or.inl (Finset.mem_union_left _ h1)
      · have h2 : e.v2 ∈ C.c2 := by
          rcases hC_cov e he with h | h
          · exact (h1 h).elim
          · exact h
        by_cases hS : e.v2 ∈ Sβ
        · left
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          rcases Finset.mem_image.mp hS with ⟨b, hbS, hbeq⟩
          refine ⟨b, hbS, ?_⟩
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hbeq.symm, h1⟩, rfl⟩
        · right
          exact Finset.mem_sdiff.mpr ⟨h2, hS⟩
    have hle := hmin C' hC'_cov
    have hSsub : Sβ ⊆ C.c2 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
      exact b.2
    have hScard : Sβ.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    have hsdiff : (C.c2 \ Sβ).card + Sβ.card = C.c2.card := Finset.card_sdiff_add_card_eq_card hSsub
    have hunion : (C.c1 ∪ Tα).card ≤ C.c1.card + Tα.card := Finset.card_union_le _ _
    simp only [Cover2.card, C'] at hle
    change S.card ≤ Tα.card
    omega
  obtain ⟨f2, hf2_inj, hf2_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' N2).mp hHall2
  -- Build the two disjoint matchings M1 and M2
  let M1 : HGraph2 α β := C.c1.attach.image (fun a => Edge2.mk a.1 (f1 a))
  let M2 : HGraph2 α β := C.c2.attach.image (fun b => Edge2.mk (f2 b) b.1)
  have hM1_sub : M1 ⊆ B := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
    have hmem := hf1_mem a
    rcases Finset.mem_image.mp hmem with ⟨e', he', heq⟩
    rw [Finset.mem_filter] at he'
    have hsame : e' = Edge2.mk a.1 (f1 a) := by
      ext
      · exact he'.2.1
      · exact heq
    rw [← hsame]
    exact he'.1
  have hM2_sub : M2 ⊆ B := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
    have hmem := hf2_mem b
    rcases Finset.mem_image.mp hmem with ⟨e', he', heq⟩
    rw [Finset.mem_filter] at he'
    have hsame : e' = Edge2.mk (f2 b) b.1 := by
      ext
      · exact heq
      · exact he'.2.1
    rw [← hsame]
    exact he'.1
  have hM1_props : ∀ e ∈ M1, e.v1 ∈ C.c1 ∧ e.v2 ∉ C.c2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
    refine ⟨a.2, ?_⟩
    rcases Finset.mem_image.mp (hf1_mem a) with ⟨e', he', heq⟩
    rw [Finset.mem_filter] at he'
    rw [← heq]
    exact he'.2.2
  have hM2_props : ∀ e ∈ M2, e.v1 ∉ C.c1 ∧ e.v2 ∈ C.c2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
    refine ⟨?_, b.2⟩
    rcases Finset.mem_image.mp (hf2_mem b) with ⟨e', he', heq⟩
    rw [Finset.mem_filter] at he'
    rw [← heq]
    exact he'.2.2
  have hM1_card : M1.card = C.c1.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a₁ a₂ h
    ext
    exact congrArg Edge2.v1 h
  have hM2_card : M2.card = C.c2.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro b₁ b₂ h
    ext
    exact congrArg Edge2.v2 h
  have hM_disj : Disjoint M1 M2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (hM2_props e he2).1 (hM1_props e he1).1
  have hM_match : IsMatching2 (M1 ∪ M2) := by
    intro e he f hf hne
    rcases Finset.mem_union.mp he with he1 | he2 <;>
      rcases Finset.mem_union.mp hf with hf1' | hf2'
    · rcases Finset.mem_image.mp he1 with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hf1' with ⟨a₂, _, rfl⟩
      have hane : a₁ ≠ a₂ := fun h => hne (by rw [h])
      refine ⟨fun hv1 => hane (Subtype.ext hv1), fun hv2 => hane (hf1_inj hv2)⟩
    · have hp1 := hM1_props e he1
      have hp2 := hM2_props f hf2'
      exact ⟨fun h => hp2.1 (h ▸ hp1.1), fun h => hp1.2 (h ▸ hp2.2)⟩
    · have hp1 := hM1_props f hf1'
      have hp2 := hM2_props e he2
      exact ⟨fun h => hp2.1 (h.symm ▸ hp1.1), fun h => hp1.2 (h.symm ▸ hp2.2)⟩
    · rcases Finset.mem_image.mp he2 with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hf2' with ⟨b₂, _, rfl⟩
      have hbne : b₁ ≠ b₂ := fun h => hne (by rw [h])
      refine ⟨fun hv1 => hbne (hf2_inj hv1), fun hv2 => hbne (Subtype.ext hv2)⟩
  have hle := le_nu2_of_matching (Finset.union_subset hM1_sub hM2_sub) hM_match
  rw [Finset.card_union_of_disjoint hM_disj, hM1_card, hM2_card] at hle
  rw [← hC_card]
  exact hle

/-- Every matching in `B` has size at most `τ(B)`. -/
lemma nu2_le_tau2 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : HGraph2 α β) : nu2 B ≤ tau2 B := by
  obtain ⟨M, hM_sub, hM_match, hM_card⟩ := exists_max_matching2 B
  obtain ⟨C, hC_cov, hC_card⟩ := exists_min_cover2 B
  rw [← hM_card, ← hC_card]
  let M1 := M.filter (fun e => e.v1 ∈ C.c1)
  let M2 := M.filter (fun e => e.v1 ∉ C.c1)
  have hpart : M1.card + M2.card = M.card := by
    have hdisj : Disjoint M1 M2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_filter.mp he2).2 (Finset.mem_filter.mp he1).2
    have hunion : M1 ∪ M2 = M := by
      ext e
      simp only [M1, M2, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h1 : M1.card ≤ C.c1.card := by
    have hinj : Set.InjOn Edge2.v1 (M1 : Set (Edge2 α β)) := by
      intro e he f hf heq
      by_contra hne
      exact (hM_match e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hne).1 heq
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    exact (Finset.mem_filter.mp he).2
  have h2 : M2.card ≤ C.c2.card := by
    have hinj : Set.InjOn Edge2.v2 (M2 : Set (Edge2 α β)) := by
      intro e he f hf heq
      by_contra hne
      exact (hM_match e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hne).2 heq
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
    rcases Finset.mem_filter.mp he with ⟨heM, he1⟩
    rcases hC_cov e (hM_sub heM) with h | h
    · exact (he1 h).elim
    · exact h
  simp only [Cover2.card]
  omega

/-- König's equality `τ(B) = ν(B)` for finite bipartite graphs. -/
theorem konig_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : HGraph2 α β) : tau2 B = nu2 B :=
  le_antisymm (konig_tau2_le_nu2 B) (nu2_le_tau2 B)

end Ryser4
