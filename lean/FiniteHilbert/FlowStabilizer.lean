import FiniteHilbert.FlowLift

/-!
# Linear stabilizer of a terminal plane of equations

The stabilizer is the space of matrices whose induced vector fields
preserve the relations. It contains the linear part of every derivation.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

def relations (a : Space H) : Submodule ℂ (Forms (embDim H) (lastDegree H)) :=
  (plane a).map (homogeneousEquiv H).symm.toLinearMap

theorem relation_mem (a : Space H) (f : Forms (embDim H) (lastDegree H)) :
    f ∈ relations a ↔ proj H f.val ∈ a.J :=
  (plane a).mem_map_equiv

theorem relations_dim (h : Shape H r) (a : Space H) :
    finrank ℂ (relations a) = r :=
  ((homogeneousEquiv H).symm.finrank_map_eq _).trans (h.plane_dim a)

def stabilizer (a : Space H) : Submodule ℂ (Square (embDim H)) where
  carrier := {T | ∀ f : relations a, proj H (fieldMap _ T f.val.val) ∈ a.J}
  zero_mem' := by
    intro f
    simp
  add_mem' := by
    intro T U ht hu f
    rw [map_add,Derivation.add_apply,map_add]
    exact a.J.add_mem (ht f) (hu f)
  smul_mem' := by
    intro c T ht f
    rw [map_smul,Derivation.smul_apply,map_smul]
    exact (a.J.restrictScalars ℂ).smul_mem c (ht f)

theorem invariant (h : Shape H r) {a : Space H} {T : Square (embDim H)}
    (ht : T ∈ stabilizer a) (f : relations a) :
    ∃ g : relations a, fieldMap _ T f.val.val = g.val.val := by
  let g : Forms (embDim H) (lastDegree H) :=
    ⟨_,field_form h.degree T f.val.property⟩
  exact ⟨⟨g,(relation_mem _ _).mpr (ht f)⟩,rfl⟩

theorem stabilizes (h : Shape H r) {a : Space H} {A : LocalModel}
    (Q : QuotientMap a A) (D : Derivation ℂ A.carrier A.carrier) (T : Square (embDim H))
    (hT : ∀ i, ∃ z ∈ plusIdeal H ^ 2,
      D (Q.π (truncVar H i)) = Q.π (lin H (T i) + z)) : T ∈ stabilizer a := by
  intro f
  rw [← Q.kernel,← lift_form Q D T hT h.degree f.val.property,
    (Q.kernel _).mpr ((relation_mem _ _).mp f.property),map_zero]

end FiniteHilbert.Terminal.Flow
