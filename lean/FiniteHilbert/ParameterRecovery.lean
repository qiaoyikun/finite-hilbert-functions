import FiniteHilbert.BoundedDescent

/-!
# Recovering parameters from a finite set of coordinates

Fixing the coordinates must fix the class. The class stabilizer
may permute the coordinates, with no prescribed bound on the group.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {B : Set ℂ} {H : HF} {a : Classes H}

theorem count_of_coordinates (hf : B.Finite) (he : classField k a = fieldOf k B) :
    count k a = trSize k B := by
  rw [← code_rank]
  apply le_antisymm
  · apply trSize_le_of_subset k hf
    rw [← he,classField_code]
    exact subset_fieldOf _ _
  apply trSize_le_of_subset k (Set.finite_range _)
  rw [← classField_code,he]
  exact subset_fieldOf _ _

theorem recover_coordinates (hf : B.Finite)
    (fix : ∀ σ, Fixes k B σ → twistOrder σ H a = a)
    (perm : ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → ∀ z ∈ B, σ z ∈ B) :
    classField k a = fieldOf k B ∧ count k a = trSize k B := by
  suffices he : classField k a = fieldOf k B from ⟨he,count_of_coordinates hf he⟩
  apply le_antisymm
  · apply (classField_le_iff (base_le k B)).mpr
    apply form_iff_fixed.mpr
    intro σ hσ
    exact fix σ ⟨fun z hz ↦ hσ.1 z (base_le _ _ hz),
      fun z hz ↦ hσ.1 z (subset_fieldOf _ _ hz)⟩
  apply fieldOf_le_closed (base_le_classField k a)
  intro z hz
  have hm : z ∈ fieldOf (classField k a) ∅ :=
    algebraic_of_finite hf fun σ hσ ↦ perm σ
      ⟨fun z h ↦ hσ.1 z (base_le_classField _ _ h),hσ.2⟩ hσ.classField_fixed z hz
  rw [(closed_iff _).mp inferInstance] at hm
  exact hm

end FiniteHilbert.Parameters
