import FiniteHilbert.BinaryChildren
import FiniteHilbert.WeightMinimum

/-! The strict order is determined by the number of distinct points
and the set of smaller block sizes. Multiplicity profiles suffice. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}

theorem SameProfile.sizes_subset (h : SameProfile u v) : sizes u ⊆ sizes v := by
  intro k hk
  obtain ⟨i,rfl⟩ := mem_sizes.mp hk
  have hp := (weightCount_pos (u := u) (m := mult u i)).mpr ⟨i,rfl⟩
  rw [h.2] at hp
  obtain ⟨j,hj⟩ := weightCount_pos.mp hp
  exact mem_sizes.mpr ⟨j,by rw [minor,minor,hj]⟩

theorem SameProfile.sizes_eq (h : SameProfile u v) : sizes u = sizes v :=
  Finset.Subset.antisymm h.sizes_subset
    (SameProfile.sizes_subset ⟨h.1.symm,h.2.symm⟩)

theorem Diagram.strict (D : Diagram H d) (hd : 0 < d) (v u : Vec d) :
    D.map v < D.map u ↔
      (distinct v = 1 ∧ 2 ≤ distinct u) ∨
      (distinct v = 2 ∧ 3 ≤ distinct u ∧ Overlap u v) := by
  have hp := distinct_pos hd u
  constructor
  · intro h
    rcases (D.order u v).mp h.le with he|hv|⟨hv,ho⟩
    · exact (h.ne he.symm).elim
    · exact .inl ⟨hv,by
        by_contra! hn
        exact h.not_ge ((D.order _ _).mpr (.inr (.inl (by omega))))⟩
    right
    refine ⟨hv,?_,ho⟩
    by_contra! hn
    apply h.not_ge
    apply (D.order _ _).mpr
    by_cases he : distinct u = 1
    · exact .inr (.inl he)
    exact .inr (.inr ⟨by omega,ho.symm⟩)
  intro h
  apply lt_of_le_of_ne
  · apply (D.order _ _).mpr
    rcases h with ⟨h,_⟩|⟨h,_,ho⟩
    · exact .inr (.inl h)
    exact .inr (.inr ⟨h,ho⟩)
  intro he
  have h' := congrArg fiberDimension he
  rw [D.dim,D.dim] at h'
  rcases h with h|h <;> omega

structure Twins (x y : Classes H) : Prop where
  below : ∀ z, z < x ↔ z < y
  above : ∀ z, x < z ↔ y < z
  dimension : orbitDimension x = orbitDimension y

theorem Diagram.twins (D : Diagram H d) (hd : 0 < d) (h : SameProfile u v) :
    Twins (D.map u) (D.map v) := by
  constructor
  · intro z
    obtain ⟨w,rfl⟩ := D.onto z
    rw [D.strict hd,D.strict hd,Overlap,Overlap,h.sizes_eq,h.1]
  · intro z
    obtain ⟨w,rfl⟩ := D.onto z
    rw [D.strict hd,D.strict hd,Overlap,Overlap,h.sizes_eq,h.1]
  rw [orbit_shift,orbit_shift,D.dim,D.dim,h.1]

theorem Twins.swap_left (h : Twins x y) (a b : Classes H) :
    Equiv.swap x y a < b ↔ a < b := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    exact (h.above b).symm
  · rw [h2]
    exact h.above b
  exact Iff.rfl

theorem Twins.swap_right (h : Twins x y) (a b : Classes H) :
    a < Equiv.swap x y b ↔ a < b := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    exact (h.below a).symm
  · rw [h2]
    exact h.below a
  exact Iff.rfl

def Twins.swap (h : Twins x y) : Classes H ≃o Classes H where
  toEquiv := Equiv.swap x y
  map_rel_iff' := by
    intro a b
    change Equiv.swap x y a ≤ Equiv.swap x y b ↔ a ≤ b
    rw [le_iff_lt_or_eq,le_iff_lt_or_eq,h.swap_left,h.swap_right,(Equiv.swap x y).injective.eq_iff]

theorem Twins.swap_dimension (h : Twins x y) (a : Classes H) :
    orbitDimension (h.swap a) = orbitDimension a := by
  change orbitDimension (Equiv.swap x y a) = _
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    exact h.dimension.symm
  · rw [h2]
    exact h.dimension
  rfl

theorem Twins.swap_arrow (h : Twins x y) (a b : Classes H) :
    Arrow (h.swap a) (h.swap b) ↔ Arrow a b := apply_covBy_apply_iff h.swap

end FiniteHilbert.BinaryForms
