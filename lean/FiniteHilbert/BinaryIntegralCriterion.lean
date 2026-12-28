import FiniteHilbert.BinaryFormCriterion
import FiniteHilbert.BinaryTableReport
import FiniteHilbert.TerminalOrders

/-!
# Completeness of the two monic table reports for integral classes

Both sides use a single rational input. Completeness concerns the
complex isomorphism class, without prescribing an integral order.
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.Parameters
namespace FiniteHilbert.BinaryForms

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {L : HF} {d q : ℕ} {k : Subfield ℂ}

open Descent

theorem rational_parameters (hd : 2 ≤ d) (a : Classes (relations d)) :
    HasForm ℚ a ↔ ∃ t : ℕ → ℚ, atRelation hd (Rat.castHom ℂ ∘ t) = a := by
  constructor
  · rw [rational_iff_primeField,relation_form_iff hd]
    rintro ⟨v,rfl⟩
    have he (i : ℕ) : ∃ r : ℚ, (r : ℂ) = (v i).val := by
      obtain ⟨r,h⟩ := (v i).property
      exact ⟨r,h⟩
    choose t ht using he
    exact ⟨t,congrArg (atRelation hd) (funext ht)⟩
  rintro ⟨t,rfl⟩
  exact (both_integral hd t).1.extend ℚ

theorem integral_reports (hd : 2 ≤ d) (a : Classes (relations d)) :
    HasForm ℤ a ↔ ∃ t : ℕ → ℚ, (tableReport d t).relation.Represents a ∧
      (tableReport d t).output.Represents ((duality hd).dual a) := by
  constructor
  · rw [integral_iff_rational,rational_parameters hd]
    rintro ⟨t,rfl⟩
    exact ⟨t,tableReport_correct hd t⟩
  exact fun ⟨_,h,_⟩ ↦ hasForm_of_sparse h

theorem output_integral_reports (hd : 2 ≤ d) (a : Classes (outputs d)) :
    HasForm ℤ a ↔ ∃ t : ℕ → ℚ, (tableReport d t).output.Represents a := by
  constructor
  · obtain ⟨b,rfl⟩ := (duality hd).dualEquiv.surjective a
    intro ha
    obtain ⟨t,_,ht⟩ := (integral_reports hd b).mp (((duality hd).dual_integral_iff b).mp ha)
    exact ⟨t,ht⟩
  exact fun ⟨_,h⟩ ↦ hasForm_of_sparse h

end FiniteHilbert.BinaryForms
