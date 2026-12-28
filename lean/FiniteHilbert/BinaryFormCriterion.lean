import FiniteHilbert.BinaryInvariantForm
import FiniteHilbert.BinaryFormFields
import FiniteHilbert.TerminalDescent

/-!
# Which terminal binary classes descend?

The monic chart over a given subfield covers every class on either
side which admits a form over the subfield. No splitting hypothesis.
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.Parameters
namespace FiniteHilbert.BinaryForms

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {L : HF} {d q : ℕ} {k : Subfield ℂ}

open Descent

theorem relation_form_iff (hd : 2 ≤ d) (k : Subfield ℂ) (a : Classes (relations d)) :
    HasForm k a ↔ ∃ t : ℕ → k, atRelation hd (k.subtype ∘ t) = a := by
  classical
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := form_entries hd h
    obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp
      (mt (pivot_failure hd k.subtype).mp hb)
    exact ⟨_,(pivot_vertices hd k.subtype hs).1.symm⟩
  rintro ⟨t,rfl⟩
  exact (forms_of_coefficients hd k (t := k.subtype ∘ t) (fun i ↦ (t i).property)).1

theorem output_form_iff (hd : 2 ≤ d) (k : Subfield ℂ) (a : Classes (outputs d)) :
    HasForm k a ↔ ∃ t : ℕ → k, atOutput hd (k.subtype ∘ t) = a := by
  obtain ⟨a,rfl⟩ := (duality hd).dualEquiv.surjective a
  change HasForm k ((duality hd).dual a) ↔ _
  rw [(duality hd).dual_form_iff,relation_form_iff]
  exact exists_congr fun _ ↦ (duality hd).dualEquiv.injective.eq_iff.symm

theorem both_models (hd : 2 ≤ d) (k : Subfield ℂ) (a : Classes (relations d)) :
    HasForm k a ↔ ∃ t : ℕ → k, atRelation hd (k.subtype ∘ t) = a ∧
      atOutput hd (k.subtype ∘ t) = (duality hd).dual a := by
  rw [relation_form_iff hd]
  exact exists_congr fun t ↦
    ⟨fun h ↦ ⟨h,congrArg (duality hd).dual h⟩,And.left⟩

end FiniteHilbert.BinaryForms
