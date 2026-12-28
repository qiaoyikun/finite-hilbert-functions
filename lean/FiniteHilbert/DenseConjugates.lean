import FiniteHilbert.ClassOrbitDimension
import FiniteHilbert.TwistTopology
import FiniteHilbert.OpenInDense

/-!
# A criterion for a dense field-automorphism orbit

For an irreducible family of laws of dimension d a class with
Zariski-dense conjugates has parameter count plus orbit dimension d,
and the converse holds. The orbit dimensions in the family can vary.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Presentation
namespace FiniteHilbert.Parameters

variable {H : HF} {k : Subfield ℂ} {S : Set (Classes H)} {a : Classes H}

theorem FixedFamily.fixed_closure (hs : FixedFamily k ∅ S) :
    FixedFamily k ∅ (closure S) := fun σ hσ _ ha ↦
  Set.MapsTo.closure (f := twistOrder σ H) (hs σ hσ) (continuous_twistOrder σ H) ha

theorem fixed_classOrbit (k : Subfield ℂ) (a : Classes H) :
    FixedFamily k ∅ (classOrbit k a) := by
  intro σ hσ b hb
  rw [← classOrbit_eq_iff,hσ.classOrbit_eq]
  exact classOrbit_eq_iff.mpr hb

theorem FixedFamily.conjugates_subset (h : FixedFamily k ∅ S) (ha : a ∈ S) :
    classOrbit k a ⊆ S := by
  rintro _ ⟨σ,hσ,rfl⟩
  exact h σ hσ _ ha

theorem FixedFamily.dense_iff (hs : FixedFamily k ∅ S) (hi : IsIrreducible S)
    (ha : a ∈ S) :
    S ⊆ closure (classOrbit k a) ↔ natDim (tableMax k a) = lawDim (laws S) := by
  rw [dense_in_iff (hs.conjugates_subset ha) hi,← classOrbit_law,family_shift,family_shift]
  exact (add_natDim_injective (offset H)).eq_iff.symm

end FiniteHilbert.Parameters
