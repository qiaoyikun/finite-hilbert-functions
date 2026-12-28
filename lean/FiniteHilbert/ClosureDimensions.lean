import FiniteHilbert.FamilyDimensions

/-! Relative closure preserves dimensions, also for nonconstructible families. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {H : HF}

theorem orbitClosure_dim (a : Classes H) :
    lawDim (orbitClosure a) = natDim (orbitDimension a) := by
  rw [← orbitDimension_spec]
  exact le_antisymm ((lawDim_mono (Set.inter_subset_right (s := X H))).trans_eq
    (lawDim_closure _)) (lawDim_mono (orbit_subset_own_closure a))

namespace Presentation

theorem familyDimension_closure (S : Set (Classes H)) :
    familyDimension (closure S) = familyDimension S := by
  apply add_natDim_injective (offset H)
  exact (family_shift _).symm.trans ((Moduli.lawDim_closure_classes S).trans (family_shift _))

theorem closure_idealDim (S : Set (Classes H)) :
    idealDim H (Space.J '' closure (classOf ⁻¹' S)) =
      idealDim H (Space.J '' (classOf ⁻¹' S)) := by
  rw [← Moduli.closure_ideals]
  exact familyDimension_closure S

theorem closure_fiber_dim (a : Classes H) :
    idealDim H (Space.J '' closure (fiber a)) = natDim (fiberDimension a) :=
  (closure_idealDim {a}).trans (fiberDimension_spec _)

end Presentation
end FiniteHilbert
