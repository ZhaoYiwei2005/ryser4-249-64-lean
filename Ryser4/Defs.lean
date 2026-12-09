import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Core Definitions for Finite $r$-Partite $r$-Uniform Hypergraphs ($r = 2, 3, 4$)

We represent finite $r$-partite $r$-uniform hypergraphs over arbitrary vertex part types
(with decidable equality) as finite sets of $r$-tuples (`Edge2`, `Edge3`, `Edge4`).
A vertex cover is a tuple of finite vertex subsets (one per part), canonically corresponding
to a finite subset of the disjoint union `V₁ ⊔ ... ⊔ Vᵣ`.
We define the matching number `ν` (`nu2`, `nu3`, `nu4`) and the transversal / vertex cover
number `τ` (`tau2`, `tau3`, `tau4`), together with their basic properties.
-/

namespace Ryser4

section Rank2

/-- A 2-partite edge (edge of a bipartite graph with parts `α` and `β`). -/
@[ext]
structure Edge2 (α β : Type*) where
  v1 : α
  v2 : β
  deriving DecidableEq

/-- A finite bipartite graph (2-partite 2-uniform hypergraph). -/
abbrev HGraph2 (α β : Type*) := Finset (Edge2 α β)

/-- Two 2-edges are vertex-disjoint across both parts. -/
def Disjoint2 {α β : Type*} (e f : Edge2 α β) : Prop :=
  e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2

/-- A matching in a 2-partite hypergraph is a pairwise vertex-disjoint edge set. -/
def IsMatching2 {α β : Type*} (M : HGraph2 α β) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint2 e f

instance {α β : Type*} [DecidableEq α] [DecidableEq β] (e f : Edge2 α β) :
    Decidable (Disjoint2 e f) :=
  inferInstanceAs (Decidable (e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2))

instance {α β : Type*} [DecidableEq α] [DecidableEq β] (M : HGraph2 α β) :
    Decidable (IsMatching2 M) :=
  inferInstanceAs (Decidable (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint2 e f))

/-- A vertex cover of a 2-partite hypergraph, given by its intersections with parts 1 and 2. -/
structure Cover2 (α β : Type*) where
  c1 : Finset α
  c2 : Finset β

namespace Cover2

def card {α β : Type*} (C : Cover2 α β) : ℕ :=
  C.c1.card + C.c2.card

def Covers {α β : Type*} (C : Cover2 α β) (H : HGraph2 α β) : Prop :=
  ∀ e ∈ H, e.v1 ∈ C.c1 ∨ e.v2 ∈ C.c2

def union {α β : Type*} [DecidableEq α] [DecidableEq β] (C D : Cover2 α β) : Cover2 α β :=
  ⟨C.c1 ∪ D.c1, C.c2 ∪ D.c2⟩

lemma card_union_le {α β : Type*} [DecidableEq α] [DecidableEq β] (C D : Cover2 α β) :
    (C.union D).card ≤ C.card + D.card := by
  simp only [card, union]
  have h1 := Finset.card_union_le C.c1 D.c1
  have h2 := Finset.card_union_le C.c2 D.c2
  omega

end Cover2

/-- Maximum matching size `ν(H)` of a finite 2-partite hypergraph. -/
def nu2 {α β : Type*} [DecidableEq α] [DecidableEq β] (H : HGraph2 α β) : ℕ :=
  (H.powerset.filter IsMatching2).sup Finset.card

lemma isMatching2_empty {α β : Type*} : IsMatching2 (∅ : HGraph2 α β) := by
  intro e he; simp at he

lemma le_nu2_of_matching {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H M : HGraph2 α β} (hsub : M ⊆ H) (hM : IsMatching2 M) : M.card ≤ nu2 H := by
  unfold nu2
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hM⟩)

lemma exists_max_matching2 {α β : Type*} [DecidableEq α] [DecidableEq β] (H : HGraph2 α β) :
    ∃ M : HGraph2 α β, M ⊆ H ∧ IsMatching2 M ∧ M.card = nu2 H := by
  have hne : (H.powerset.filter IsMatching2).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset H), isMatching2_empty⟩⟩
  obtain ⟨M, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hM_mem
  exact ⟨M, hM_mem.1, hM_mem.2, hM_eq.symm⟩

lemma exists_cover2 {α β : Type*} [DecidableEq α] [DecidableEq β] (H : HGraph2 α β) :
    ∃ n : ℕ, ∃ C : Cover2 α β, C.Covers H ∧ C.card = n := by
  refine ⟨(H.image Edge2.v1).card, ⟨H.image Edge2.v1, ∅⟩, ?_, ?_⟩
  · intro e he
    left
    exact Finset.mem_image_of_mem Edge2.v1 he
  · simp [Cover2.card]

/-- Transversal / vertex cover number `τ(H)` of a finite 2-partite hypergraph. -/
noncomputable def tau2 {α β : Type*} [DecidableEq α] [DecidableEq β] (H : HGraph2 α β) : ℕ := by
  classical
  exact Nat.find (exists_cover2 H)

lemma exists_min_cover2 {α β : Type*} [DecidableEq α] [DecidableEq β] (H : HGraph2 α β) :
    ∃ C : Cover2 α β, C.Covers H ∧ C.card = tau2 H := by
  classical
  unfold tau2
  exact Nat.find_spec (exists_cover2 H)

lemma tau2_le_of_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    {H : HGraph2 α β} {C : Cover2 α β} (hC : C.Covers H) : tau2 H ≤ C.card := by
  classical
  unfold tau2
  exact Nat.find_min' (exists_cover2 H) ⟨C, hC, rfl⟩

end Rank2

section Rank3

/-- A 3-partite 3-uniform hyperedge. -/
@[ext]
structure Edge3 (α β γ : Type*) where
  v1 : α
  v2 : β
  v3 : γ
  deriving DecidableEq

/-- A finite 3-partite 3-uniform hypergraph. -/
abbrev HGraph3 (α β γ : Type*) := Finset (Edge3 α β γ)

/-- Two 3-edges are vertex-disjoint across all three parts. -/
def Disjoint3 {α β γ : Type*} (e f : Edge3 α β γ) : Prop :=
  e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 ∧ e.v3 ≠ f.v3

/-- A matching in a 3-partite 3-uniform hypergraph. -/
def IsMatching3 {α β γ : Type*} (M : HGraph3 α β γ) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint3 e f

instance {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e f : Edge3 α β γ) : Decidable (Disjoint3 e f) :=
  inferInstanceAs (Decidable (e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 ∧ e.v3 ≠ f.v3))

instance {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (M : HGraph3 α β γ) : Decidable (IsMatching3 M) :=
  inferInstanceAs (Decidable (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint3 e f))

/-- A vertex cover of a 3-partite 3-uniform hypergraph. -/
structure Cover3 (α β γ : Type*) where
  c1 : Finset α
  c2 : Finset β
  c3 : Finset γ

namespace Cover3

def card {α β γ : Type*} (C : Cover3 α β γ) : ℕ :=
  C.c1.card + C.c2.card + C.c3.card

def Covers {α β γ : Type*} (C : Cover3 α β γ) (H : HGraph3 α β γ) : Prop :=
  ∀ e ∈ H, e.v1 ∈ C.c1 ∨ e.v2 ∈ C.c2 ∨ e.v3 ∈ C.c3

def empty {α β γ : Type*} : Cover3 α β γ := ⟨∅, ∅, ∅⟩

def union {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (C D : Cover3 α β γ) : Cover3 α β γ :=
  ⟨C.c1 ∪ D.c1, C.c2 ∪ D.c2, C.c3 ∪ D.c3⟩

lemma card_empty {α β γ : Type*} : (empty : Cover3 α β γ).card = 0 := by
  simp [empty, card]

lemma card_union_le {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (C D : Cover3 α β γ) : (C.union D).card ≤ C.card + D.card := by
  simp only [card, union]
  have h1 := Finset.card_union_le C.c1 D.c1
  have h2 := Finset.card_union_le C.c2 D.c2
  have h3 := Finset.card_union_le C.c3 D.c3
  omega

end Cover3

/-- Maximum matching size `ν(H)` of a finite 3-partite 3-uniform hypergraph. -/
def nu3 {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (H : HGraph3 α β γ) : ℕ :=
  (H.powerset.filter IsMatching3).sup Finset.card

lemma isMatching3_empty {α β γ : Type*} : IsMatching3 (∅ : HGraph3 α β γ) := by
  intro e he; simp at he

lemma le_nu3_of_matching {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {H M : HGraph3 α β γ} (hsub : M ⊆ H) (hM : IsMatching3 M) : M.card ≤ nu3 H := by
  unfold nu3
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hM⟩)

lemma exists_max_matching3 {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (H : HGraph3 α β γ) : ∃ M : HGraph3 α β γ, M ⊆ H ∧ IsMatching3 M ∧ M.card = nu3 H := by
  have hne : (H.powerset.filter IsMatching3).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset H), isMatching3_empty⟩⟩
  obtain ⟨M, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hM_mem
  exact ⟨M, hM_mem.1, hM_mem.2, hM_eq.symm⟩

lemma exists_cover3 {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (H : HGraph3 α β γ) : ∃ n : ℕ, ∃ C : Cover3 α β γ, C.Covers H ∧ C.card = n := by
  refine ⟨(H.image Edge3.v1).card, ⟨H.image Edge3.v1, ∅, ∅⟩, ?_, ?_⟩
  · intro e he
    left
    exact Finset.mem_image_of_mem Edge3.v1 he
  · simp [Cover3.card]

/-- Transversal / vertex cover number `τ(H)` of a finite 3-partite 3-uniform hypergraph. -/
noncomputable def tau3 {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (H : HGraph3 α β γ) : ℕ := by
  classical
  exact Nat.find (exists_cover3 H)

lemma exists_min_cover3 {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (H : HGraph3 α β γ) : ∃ C : Cover3 α β γ, C.Covers H ∧ C.card = tau3 H := by
  classical
  unfold tau3
  exact Nat.find_spec (exists_cover3 H)

lemma tau3_le_of_cover {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {H : HGraph3 α β γ} {C : Cover3 α β γ} (hC : C.Covers H) : tau3 H ≤ C.card := by
  classical
  unfold tau3
  exact Nat.find_min' (exists_cover3 H) ⟨C, hC, rfl⟩

lemma tau3_mono {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {H₁ H₂ : HGraph3 α β γ} (h : H₁ ⊆ H₂) : tau3 H₁ ≤ tau3 H₂ := by
  obtain ⟨C, hC, hcard⟩ := exists_min_cover3 H₂
  rw [← hcard]
  exact tau3_le_of_cover (fun e he => hC e (h he))

end Rank3

section Rank4

/-- A 4-partite 4-uniform hyperedge. -/
@[ext]
structure Edge4 (α β γ δ : Type*) where
  v1 : α
  v2 : β
  v3 : γ
  v4 : δ
  deriving DecidableEq

/-- A finite 4-partite 4-uniform hypergraph. -/
abbrev HGraph4 (α β γ δ : Type*) := Finset (Edge4 α β γ δ)

/-- Two 4-edges are vertex-disjoint across all four parts. -/
def Disjoint4 {α β γ δ : Type*} (e f : Edge4 α β γ δ) : Prop :=
  e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 ∧ e.v3 ≠ f.v3 ∧ e.v4 ≠ f.v4

/-- Two 4-edges intersect in at least one part. -/
def Intersect4 {α β γ δ : Type*} (e f : Edge4 α β γ δ) : Prop :=
  e.v1 = f.v1 ∨ e.v2 = f.v2 ∨ e.v3 = f.v3 ∨ e.v4 = f.v4

lemma intersect4_iff_not_disjoint4 {α β γ δ : Type*} (e f : Edge4 α β γ δ) :
    Intersect4 e f ↔ ¬ Disjoint4 e f := by
  unfold Intersect4 Disjoint4
  tauto

lemma disjoint4_symm {α β γ δ : Type*} {e f : Edge4 α β γ δ} (h : Disjoint4 e f) :
    Disjoint4 f e :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

lemma intersect4_symm {α β γ δ : Type*} {e f : Edge4 α β γ δ} (h : Intersect4 e f) :
    Intersect4 f e := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))

/-- A matching in a 4-partite 4-uniform hypergraph. -/
def IsMatching4 {α β γ δ : Type*} (M : HGraph4 α β γ δ) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint4 e f

/-- A 4-partite hypergraph is intersecting if every two edges share a vertex. -/
def IsIntersecting4 {α β γ δ : Type*} (H : HGraph4 α β γ δ) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, Intersect4 e f

instance {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (e f : Edge4 α β γ δ) : Decidable (Disjoint4 e f) :=
  inferInstanceAs (Decidable (e.v1 ≠ f.v1 ∧ e.v2 ≠ f.v2 ∧ e.v3 ≠ f.v3 ∧ e.v4 ≠ f.v4))

instance {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (M : HGraph4 α β γ δ) : Decidable (IsMatching4 M) :=
  inferInstanceAs (Decidable (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint4 e f))

/-- A vertex cover of a 4-partite 4-uniform hypergraph, given by its intersections
    with the four vertex parts `V₁, V₂, V₃, V₄`. -/
structure Cover4 (α β γ δ : Type*) where
  c1 : Finset α
  c2 : Finset β
  c3 : Finset γ
  c4 : Finset δ

namespace Cover4

def card {α β γ δ : Type*} (C : Cover4 α β γ δ) : ℕ :=
  C.c1.card + C.c2.card + C.c3.card + C.c4.card

def Covers {α β γ δ : Type*} (C : Cover4 α β γ δ) (H : HGraph4 α β γ δ) : Prop :=
  ∀ e ∈ H, e.v1 ∈ C.c1 ∨ e.v2 ∈ C.c2 ∨ e.v3 ∈ C.c3 ∨ e.v4 ∈ C.c4

def empty {α β γ δ : Type*} : Cover4 α β γ δ := ⟨∅, ∅, ∅, ∅⟩

def union {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (C D : Cover4 α β γ δ) : Cover4 α β γ δ :=
  ⟨C.c1 ∪ D.c1, C.c2 ∪ D.c2, C.c3 ∪ D.c3, C.c4 ∪ D.c4⟩

lemma card_empty {α β γ δ : Type*} : (empty : Cover4 α β γ δ).card = 0 := by
  simp [empty, card]

lemma covers_empty {α β γ δ : Type*} (C : Cover4 α β γ δ) : C.Covers ∅ := by
  intro e he; simp at he

lemma covers_mono {α β γ δ : Type*} {C : Cover4 α β γ δ} {H₁ H₂ : HGraph4 α β γ δ}
    (hC : C.Covers H₂) (hsub : H₁ ⊆ H₂) : C.Covers H₁ :=
  fun e he => hC e (hsub he)

lemma covers_union_of_covers {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] {C D : Cover4 α β γ δ} {H₁ H₂ : HGraph4 α β γ δ}
    (hC : C.Covers H₁) (hD : D.Covers H₂) : (C.union D).Covers (H₁ ∪ H₂) := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · rcases hC e he with h | h | h | h
    · exact Or.inl (Finset.mem_union_left _ h)
    · exact Or.inr (Or.inl (Finset.mem_union_left _ h))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_left _ h)))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ h)))
  · rcases hD e he with h | h | h | h
    · exact Or.inl (Finset.mem_union_right _ h)
    · exact Or.inr (Or.inl (Finset.mem_union_right _ h))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_union_right _ h)))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_right _ h)))

lemma card_union_le {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] (C D : Cover4 α β γ δ) : (C.union D).card ≤ C.card + D.card := by
  simp only [card, union]
  have h1 := Finset.card_union_le C.c1 D.c1
  have h2 := Finset.card_union_le C.c2 D.c2
  have h3 := Finset.card_union_le C.c3 D.c3
  have h4 := Finset.card_union_le C.c4 D.c4
  omega

/-- Canonical equivalence with a single vertex set in `α ⊕ β ⊕ γ ⊕ δ`. -/
def toSumFinset {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (C : Cover4 α β γ δ) : Finset (α ⊕ β ⊕ γ ⊕ δ) :=
  C.c1.image Sum.inl ∪
    (C.c2.image (Sum.inr ∘ Sum.inl) ∪
      (C.c3.image (Sum.inr ∘ Sum.inr ∘ Sum.inl) ∪
        C.c4.image (Sum.inr ∘ Sum.inr ∘ Sum.inr)))

lemma card_toSumFinset {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] (C : Cover4 α β γ δ) : C.toSumFinset.card = C.card := by
  unfold toSumFinset card
  have hd1 : Disjoint (C.c1.image (Sum.inl : α → α ⊕ β ⊕ γ ⊕ δ))
      (C.c2.image ((Sum.inr : β ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) ∘ Sum.inl) ∪
        (C.c3.image ((Sum.inr : β ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) ∘ Sum.inr ∘ Sum.inl) ∪
          C.c4.image ((Sum.inr : β ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) ∘ Sum.inr ∘ Sum.inr))) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_image, Function.comp_apply] at hy
    rcases hy with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hd2 : Disjoint (C.c2.image ((Sum.inr : β ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) ∘ Sum.inl))
      (C.c3.image ((Sum.inr : β ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) ∘ Sum.inr ∘ Sum.inl) ∪
        C.c4.image ((Sum.inr : β ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) ∘ Sum.inr ∘ Sum.inr)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
    simp only [Finset.mem_union, Finset.mem_image, Function.comp_apply] at hy
    rcases hy with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hd3 : Disjoint (C.c3.image ((Sum.inr : β ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) ∘ Sum.inr ∘ Sum.inl))
      (C.c4.image ((Sum.inr : β ⊕ γ ⊕ δ → α ⊕ β ⊕ γ ⊕ δ) ∘ Sum.inr ∘ Sum.inr)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    simp only [Finset.mem_image, Function.comp_apply] at hy
    rcases hy with ⟨_, _, h⟩
    cases h
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3]
  have hi1 : Function.Injective (Sum.inl : α → α ⊕ β ⊕ γ ⊕ δ) := Sum.inl_injective
  have hi2 : Function.Injective (Sum.inr ∘ Sum.inl : β → α ⊕ β ⊕ γ ⊕ δ) :=
    Sum.inr_injective.comp Sum.inl_injective
  have hi3 : Function.Injective (Sum.inr ∘ Sum.inr ∘ Sum.inl : γ → α ⊕ β ⊕ γ ⊕ δ) :=
    Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective)
  have hi4 : Function.Injective (Sum.inr ∘ Sum.inr ∘ Sum.inr : δ → α ⊕ β ⊕ γ ⊕ δ) :=
    Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective)
  rw [Finset.card_image_of_injective _ hi1, Finset.card_image_of_injective _ hi2,
      Finset.card_image_of_injective _ hi3, Finset.card_image_of_injective _ hi4]
  omega

end Cover4

/-- Maximum matching size `ν(H)` of a finite 4-partite 4-uniform hypergraph. -/
def nu4 {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (H : HGraph4 α β γ δ) : ℕ :=
  (H.powerset.filter IsMatching4).sup Finset.card

lemma isMatching4_empty {α β γ δ : Type*} : IsMatching4 (∅ : HGraph4 α β γ δ) := by
  intro e he; simp at he

lemma le_nu4_of_matching {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] {H M : HGraph4 α β γ δ} (hsub : M ⊆ H) (hM : IsMatching4 M) :
    M.card ≤ nu4 H := by
  unfold nu4
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hM⟩)

lemma exists_max_matching4 {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] (H : HGraph4 α β γ δ) :
    ∃ M : HGraph4 α β γ δ, M ⊆ H ∧ IsMatching4 M ∧ M.card = nu4 H := by
  have hne : (H.powerset.filter IsMatching4).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset H), isMatching4_empty⟩⟩
  obtain ⟨M, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hM_mem
  exact ⟨M, hM_mem.1, hM_mem.2, hM_eq.symm⟩

lemma isIntersecting4_of_nu4_le_one {α β γ δ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ] {H : HGraph4 α β γ δ} (hnu : nu4 H ≤ 1) :
    IsIntersecting4 H := by
  intro e he f hf
  rw [intersect4_iff_not_disjoint4]
  intro hdisj
  have hne : e ≠ f := fun h => hdisj.1 (by rw [h])
  have hM : IsMatching4 ({e, f} : HGraph4 α β γ δ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hdisj
    · exact disjoint4_symm hdisj
    · exact (hxy rfl).elim
  have hsub : ({e, f} : HGraph4 α β γ δ) ⊆ H := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({e, f} : HGraph4 α β γ δ).card = 2 := Finset.card_pair hne
  have hle := le_nu4_of_matching hsub hM
  omega

lemma exists_cover4 {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] (H : HGraph4 α β γ δ) :
    ∃ n : ℕ, ∃ C : Cover4 α β γ δ, C.Covers H ∧ C.card = n := by
  refine ⟨(H.image Edge4.v1).card, ⟨H.image Edge4.v1, ∅, ∅, ∅⟩, ?_, ?_⟩
  · intro e he
    left
    exact Finset.mem_image_of_mem Edge4.v1 he
  · simp [Cover4.card]

/-- Transversal / vertex cover number `τ(H)` of a finite 4-partite 4-uniform hypergraph. -/
noncomputable def tau4 {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] (H : HGraph4 α β γ δ) : ℕ := by
  classical
  exact Nat.find (exists_cover4 H)

lemma exists_min_cover4 {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] (H : HGraph4 α β γ δ) :
    ∃ C : Cover4 α β γ δ, C.Covers H ∧ C.card = tau4 H := by
  classical
  unfold tau4
  exact Nat.find_spec (exists_cover4 H)

lemma tau4_le_of_cover {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] {H : HGraph4 α β γ δ} {C : Cover4 α β γ δ} (hC : C.Covers H) :
    tau4 H ≤ C.card := by
  classical
  unfold tau4
  exact Nat.find_min' (exists_cover4 H) ⟨C, hC, rfl⟩

lemma tau4_empty {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] : tau4 (∅ : HGraph4 α β γ δ) = 0 := by
  have h := tau4_le_of_cover (C := (Cover4.empty : Cover4 α β γ δ)) (Cover4.covers_empty _)
  simp [Cover4.card_empty] at h
  exact h

lemma tau4_mono {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] {H₁ H₂ : HGraph4 α β γ δ} (h : H₁ ⊆ H₂) : tau4 H₁ ≤ tau4 H₂ := by
  obtain ⟨C, hC, hcard⟩ := exists_min_cover4 H₂
  rw [← hcard]
  exact tau4_le_of_cover (Cover4.covers_mono hC h)

lemma tau4_union_le {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] (H₁ H₂ : HGraph4 α β γ δ) : tau4 (H₁ ∪ H₂) ≤ tau4 H₁ + tau4 H₂ := by
  obtain ⟨C₁, hC₁, hc₁⟩ := exists_min_cover4 H₁
  obtain ⟨C₂, hC₂, hc₂⟩ := exists_min_cover4 H₂
  have hcov := Cover4.covers_union_of_covers hC₁ hC₂
  have hle := tau4_le_of_cover hcov
  have hcard := Cover4.card_union_le C₁ C₂
  omega

lemma tau4_biUnion_le {ι α β γ δ : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [DecidableEq δ] (s : Finset ι) (f : ι → HGraph4 α β γ δ) :
    tau4 (s.biUnion f) ≤ ∑ i ∈ s, tau4 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [tau4_empty]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (tau4_union_le _ _) (Nat.add_le_add_left ih _)

end Rank4

end Ryser4
