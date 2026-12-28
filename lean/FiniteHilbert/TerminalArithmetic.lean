import FiniteHilbert.TerminalConjugation
import FiniteHilbert.ConjugatePresentation
import FiniteHilbert.TerminalOrbits
import FiniteHilbert.CompareByFields

/-!
# The arithmetic of the annihilator correspondence

One argument applies in arbitrary degree and embedding dimension.
It gives a proof of equality of modalities independent of any
stratification by orbit dimension.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

variable (σ : ℂ ≃+* ℂ)

theorem twist_opposite (p : Space H) :
    h.opposite (twistPoint σ p) = twistPoint σ (h.opposite p) := by
  apply h.right.plane_injective
  ext w
  obtain ⟨w,rfl⟩ := (topTwist σ _).surjective w
  rw [twist_plane,plane_opposite,plane_opposite,h.mem_perp,h.mem_perp]
  constructor
  · intro a z hz
    have he := a _ ((twist_plane σ p z).mpr hz)
    rwa [h.polar_twist,map_eq_zero_iff _ σ.injective] at he
  intro a z hz
  obtain ⟨z,rfl⟩ := (topTwist σ _).surjective z
  rw [h.polar_twist,a _ ((twist_plane σ p z).mp hz),map_zero]

theorem dual_twist (a : Classes H) :
    h.dual (twistOrder σ H a) = twistOrder σ K (h.dual a) := by
  obtain ⟨p,rfl⟩ := classOf_surjective _ a
  rw [← classOf_twist,h.dual_class,h.dual_class,h.twist_opposite,classOf_twist]

variable (k : Subfield ℂ)

theorem moduli_eq (a : Classes H) :
    moduliField k (h.dual a) = moduliField k a :=
  moduliField_of_injective h.dualEquiv.injective (fun σ _ ↦ h.dual_twist σ) a

theorem classField_eq (a : Classes H) :
    classField k (h.dual a) = classField k a := by
  rw [classField_moduliField,classField_moduliField,h.moduli_eq]

theorem count_eq (a : Classes H) :
    count k (h.dual a) = count k a :=
  count_eq_of_field (h.classField_eq k a)

def levelEquiv (i : ℕ) :
    {a : Classes H // count k a = i} ≃ {b : Classes K // count k b = i} :=
  Equiv.subtypeEquiv h.dualEquiv (fun a ↦ by
    change count k a = i ↔ count k (h.dual a) = i
    rw [h.count_eq])

include h in
theorem arithmetic_modality (r : ℕ) :
    ModalityAtLeast H r ↔ ModalityAtLeast K r := by
  let k := (algebraMap ℚ ℂ).fieldRange
  letI : Countable k := (Set.countable_range (algebraMap ℚ ℂ)).to_subtype
  exact equivariant_modality (k := k) h.dualEquiv (fun σ _ ↦ h.dual_twist σ) r

include h in
theorem arithmetic_exactly (r : ℕ) :
    ModalityExactly H r ↔ ModalityExactly K r :=
  and_congr (h.arithmetic_modality _) (not_congr (h.arithmetic_modality _))

end FiniteHilbert.Terminal.Paired
