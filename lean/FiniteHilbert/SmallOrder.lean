import FiniteHilbert.OrderCounts
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma

/-!
# Finite orders given by short lists

An entry of `below` lists the strictly lower vertices. The certificates check
transitivity, the topological ordering and the transitive reduction. In
particular no edge is inferred just from a dimension count.
-/

namespace FiniteHilbert

/-- Keep the lower targets for which no intermediate lower vertex exists. -/
def immediate {n : ℕ} (down : Fin n → List (Fin n)) (i : Fin n) : List (Fin n) :=
  (down i).filter fun j ↦ (down i).all fun k ↦ decide (j ∉ down k)

structure SmallOrder (n : ℕ) where
  name : Fin n → String
  below : Fin n → List (Fin n)
  children : Fin n → List (Fin n)
  sorted : ∀ i, ∀ j ∈ below i, i < j
  trans : ∀ i, ∀ j ∈ below i, ∀ k ∈ below j, k ∈ below i
  reduction : ∀ i, immediate below i = children i
  distinct : ∀ i, (children i).Nodup

namespace SmallOrder

variable {n : ℕ} (D : SmallOrder n)

structure Vertex (D : SmallOrder n) where
  idx : Fin n
  deriving DecidableEq

def enum : Fin n ≃ D.Vertex where
  toFun := Vertex.mk
  invFun := Vertex.idx
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype D.Vertex := Fintype.ofEquiv _ D.enum

theorem vertices : Nat.card D.Vertex = n := (Nat.card_congr D.enum.symm).trans (Nat.card_fin n)

instance : PartialOrder D.Vertex where
  le x y := x.idx = y.idx ∨ x.idx ∈ D.below y.idx
  le_refl x := .inl rfl
  le_trans := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ (h | h) (e | e)
    · exact .inl (h.trans e)
    · exact .inr (h.symm ▸ e)
    · exact .inr (e ▸ h)
    · exact .inr (D.trans _ _ e _ h)
  le_antisymm := by
    intro x y h e
    apply D.enum.symm.injective
    exact h.elim id fun h ↦ e.elim Eq.symm fun e ↦
      ((D.sorted _ _ h).not_ge (D.sorted _ _ e).le).elim

theorem lt_iff (x y : D.Vertex) : x < y ↔ x.idx ∈ D.below y.idx := by
  constructor
  · exact fun h ↦ h.le.resolve_left fun he ↦ h.ne (D.enum.symm.injective he)
  intro h
  exact lt_of_le_of_ne (.inr h) fun he ↦
    (D.sorted _ _ h).ne (congrArg Vertex.idx he.symm)

theorem edge_iff (x y : D.Vertex) : x ⋖ y ↔ x.idx ∈ D.children y.idx := by
  rw [← D.reduction, immediate, List.mem_filter, List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨(D.lt_iff _ _).mp h.lt, fun i hi hx ↦
      h.2 ((D.lt_iff x ⟨i⟩).mpr hx) ((D.lt_iff ⟨i⟩ y).mpr hi)⟩
  rintro ⟨h, h'⟩
  exact ⟨(D.lt_iff _ _).mpr h, fun z hx hy ↦
    h' _ ((D.lt_iff _ _).mp hy) ((D.lt_iff _ _).mp hx)⟩

theorem isBottom (i : Fin n) (h : ∀ j, i = j ∨ i ∈ D.below j) : ∀ x, D.enum i ≤ x :=
  fun x ↦ h x.idx

theorem isTop (i : Fin n) (h : ∀ j, j = i ∨ j ∈ D.below i) : ∀ x, x ≤ D.enum i :=
  fun x ↦ h x.idx

theorem max_iff (x : D.Vertex) : IsMax x ↔ ∀ i, x.idx ∉ D.below i := by
  constructor
  · intro hx i hi
    have he := (D.lt_iff x ⟨i⟩).mpr hi
    exact he.not_ge (hx he.le)
  intro h y hy
  exact le_of_eq (D.enum.symm.injective (hy.resolve_right (h y.idx))).symm

def edgeListEquiv : Edges D.Vertex ≃ Σ i : Fin n, ↥(D.children i).toFinset where
  toFun e := ⟨e.val.1.idx, e.val.2.idx, List.mem_toFinset.mpr ((D.edge_iff _ _).mp e.property)⟩
  invFun e := ⟨(⟨e.1⟩, ⟨e.2.val⟩), (D.edge_iff _ _).mpr (List.mem_toFinset.mp e.2.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem covers : coverCount D.Vertex = (List.ofFn fun i ↦ (D.children i).length).sum := by
  unfold coverCount
  rw [Nat.card_congr D.edgeListEquiv, Nat.card_sigma, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup (D.distinct i)]

theorem twoMax (i j : Fin n) (hne : i ≠ j)
    (h : ∀ k, (∀ l, k ∉ D.below l) ↔ k = i ∨ k = j) :
    Nat.card {x : D.Vertex // IsMax x} = 2 := by
  have e (x : D.Vertex) : IsMax x ↔ x.idx = i ∨ x.idx = j := (D.max_iff _).trans (h x.idx)
  refine Nat.card_eq_two_iff.mpr
    ⟨⟨D.enum i, (e _).mpr (.inl rfl)⟩, ⟨D.enum j, (e _).mpr (.inr rfl)⟩,
      fun h ↦ hne (congrArg (Vertex.idx ∘ Subtype.val) h), Set.eq_univ_of_forall ?_⟩
  rintro ⟨⟨k⟩, hk⟩
  rcases (e _).mp hk with he | he
  · change k = i at he
    subst k
    exact .inl rfl
  · change k = j at he
    subst k
    exact .inr rfl

end SmallOrder

end FiniteHilbert
