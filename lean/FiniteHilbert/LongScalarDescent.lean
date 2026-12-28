import FiniteHilbert.LongScalarForm
import FiniteHilbert.RationalForm

/-! Exact criteria over arbitrary subfields, including the prime field. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u v : Vec r}

variable (hd : 2 ≤ d) (hl : d < e)
variable {k : Subfield ℂ} {a : Classes (hilbert d e)} {p : ℂ[X]}

open FiniteHilbert.Descent

/-- The same polynomial works for all subfields, even when the roots do not descend. -/
theorem universal_polynomial (a : Classes (hilbert d e)) :
    ∃ p : ℂ[X], p.natDegree ≤ d-2 ∧ Reduced p ∧ a = atPolynomial hd hl.le p ∧
      ∀ k : Subfield ℂ, HasForm k a ↔ ∀ i, p.coeff i ∈ k := by
  obtain ⟨p,hp,hr,ha,hs⟩ := invariant_polynomial hd hl a
  refine ⟨p,hp,hr,ha,fun k ↦ ⟨fun h i ↦ fixed_iff_mem.mp ?_,?_⟩⟩
  · intro σ hσ
    change σ.toRingHom _ = _
    rw [← coeff_map,hs σ (hσ.class_of_form h)]
  intro h
  exact (congrArg (HasForm k) ha).mpr (coefficient_form hd hl.le h)

include hd hl

theorem moduli_le_iff {L : Subfield ℂ} (hk : k ≤ L) :
    moduliField k a ≤ L ↔ HasForm L a := by
  refine ⟨fun h ↦ ?_,moduliField_le_of_form hk⟩
  obtain ⟨p,_,_,ha,hp⟩ := over_moduli hd hl k a
  exact (congrArg (HasForm L) ha).mpr (coefficient_form hd hl.le (fun i ↦ h (hp i)))

theorem form_iff_moduli (k : Subfield ℂ) (a : Classes (hilbert d e)) :
    HasForm k a ↔ moduliField k a = k := by
  rw [← moduli_le_iff hd hl (le_refl k)]
  exact ⟨fun h ↦ le_antisymm h (base_le_moduliField _ _),fun h ↦ h.le⟩

theorem descent_iff_fixed (k : Subfield ℂ) (a : Classes (hilbert d e)) :
    HasForm k a ↔ ∀ σ, Fixes k ∅ σ → twistOrder σ _ a = a := by
  refine ⟨fun h _ hσ ↦ hσ.class_of_form h,fun hs ↦ ?_⟩
  apply (moduli_le_iff hd hl (le_refl k)).mp
  exact fun _ hz ↦ fixed_iff_mem.mp fun σ hσ ↦ mem_moduliField.mp hz σ hσ (hs σ hσ)

theorem integral_iff_fixed (a : Classes (hilbert d e)) :
    HasForm ℤ a ↔ ∀ σ, twistOrder σ _ a = a := by
  rw [integral_iff_rational,rational_iff_primeField,descent_iff_fixed hd hl]
  refine ⟨fun h σ ↦ h σ ⟨?_,by simp⟩,fun h σ _ ↦ h σ⟩
  rintro _ ⟨x,rfl⟩
  simp

end FiniteHilbert.LongScalar
