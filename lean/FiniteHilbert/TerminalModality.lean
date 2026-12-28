import FiniteHilbert.TerminalDimension
import FiniteHilbert.FiberThresholds

/-!
# Equality of all modality thresholds and of all dimension drops
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

theorem family_eq (S : Set (Classes H)) :
    familyDimension (h.dual '' S) = familyDimension S := by
  have he : classOf ⁻¹' (h.dual '' S) = h.opposite '' (classOf ⁻¹' S) := by
    ext x
    obtain ⟨a,rfl⟩ := h.presentations.surjective x
    change classOf (h.opposite a) ∈ h.dual '' S ↔ _
    rw [← dual_class]
    exact h.dualEquiv.injective.mem_set_image.trans
      (h.presentations.injective.mem_set_image (s := classOf ⁻¹' S) (a := a)).symm
  rw [familyDimension,he,h.dim_eq]
  rfl

theorem fiber_eq (a : Classes H) : fiberDimension (h.dual a) = fiberDimension a :=
  fiber_of_families h.dualEquiv h.family_eq a

theorem drop_eq (a b : Classes H) :
    orbitDimension (h.dual a) - orbitDimension (h.dual b) =
      orbitDimension a - orbitDimension b := by
  rw [Presentation.drop_eq,Presentation.drop_eq,h.fiber_eq,h.fiber_eq]

theorem law_shift (S : Set (Classes H)) :
    lawDim (laws (h.dual '' S)) + natDim (offset H) =
      lawDim (laws S) + natDim (offset K) := by
  rw [family_shift,family_shift,h.family_eq,add_right_comm]

include h

theorem modality_iff (r : ℕ) : ModalityAtLeast H r ↔ ModalityAtLeast K r :=
  modality_of_families h.dualEquiv h.family_eq r

theorem exactly_iff (r : ℕ) : ModalityExactly H r ↔ ModalityExactly K r :=
  and_congr (h.modality_iff r) (not_congr (h.modality_iff (r+1)))

end FiniteHilbert.Terminal.Paired
