import FiniteHilbert.PlaneReach

/-!
# The specialization order of both plane cubic profiles

The smaller class is the more special one. Levels and the projective
invariant suffice for comparisons of distinct vertices.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open Vertex
variable {u v w : Vertex}

def Below (v u : Vertex) : Prop :=
  v = u ∨ level v < level u ∧ (v.key = none ∨ v.key = u.key)

theorem compare_iff : algebra v ≤ algebra u ↔ Below v u := by
  constructor
  · intro h
    by_cases he : v = u
    · exact .inl he
    exact .inr (necessary h he)
  rintro (rfl|⟨h,hk⟩)
  · exact le_rfl
  exact reach h hk

instance : PartialOrder Vertex where
  le := Below
  le_refl _ := Or.inl rfl
  le_antisymm _ _ h g := algebra_injective (le_antisymm (compare_iff.mpr h) (compare_iff.mpr g))
  le_trans _ _ _ h g := compare_iff.mp ((compare_iff.mpr h).trans (compare_iff.mpr g))

theorem below_iff :
    v ≤ u ↔ v = u ∨ level v < level u ∧ (v.key = none ∨ v.key = u.key) := Iff.rfl

theorem strict_iff : v < u ↔ level v < level u ∧ (v.key = none ∨ v.key = u.key) := by
  constructor
  · intro h; exact (below_iff.mp h.le).resolve_left h.ne
  intro h
  exact lt_of_le_of_ne (.inr h) (fun e ↦ h.1.ne (congrArg _ e))

theorem edge_iff : Edge u v ↔ v ⋖ u := by
  constructor
  · rintro ⟨he,hk⟩
    refine ⟨strict_iff.mpr ⟨by omega,hk⟩,?_⟩
    intro x hv hx
    have := (strict_iff.mp hv).1
    have := (strict_iff.mp hx).1
    omega
  rintro ⟨hv,hn⟩
  obtain ⟨h,hk⟩ := strict_iff.mp hv
  refine ⟨?_,hk⟩
  by_contra he
  obtain ⟨w,hw,hk'⟩ := interpolate (show level v + 1 < level u by omega)
  exact hn (c := w) (strict_iff.mpr ⟨by omega,.inr hk'.symm⟩)
    (strict_iff.mpr ⟨by omega,by rwa [hk']⟩)

def diagram : Vertex ≃o Classes relH where
  toEquiv := classes
  map_rel_iff' := compare_iff

def dualDiagram : Vertex ≃o Classes outH := diagram.trans polarPair.orderIso

theorem covers : Arrow (diagram u) (diagram v) ↔ Edge u v :=
  (apply_covBy_apply_iff diagram).trans edge_iff.symm

theorem dual_covers : Arrow (dualDiagram u) (dualDiagram v) ↔ Edge u v :=
  (apply_covBy_apply_iff dualDiagram).trans edge_iff.symm

end FiniteHilbert.TernaryCubic
