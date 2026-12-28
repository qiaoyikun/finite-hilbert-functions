import FiniteHilbert.BinaryConjugation
import FiniteHilbert.BinaryRescale
import FiniteHilbert.BoundedDescent
import FiniteHilbert.FiniteFields

/-!
# Fields of definition supplied by monic coordinates
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal FiniteHilbert.ScalarTail
open FiniteHilbert.SingleBinary FiniteHilbert.Parameters FiniteHilbert.Moduli
namespace FiniteHilbert.BinaryForms

variable {d : ℕ} (hd : 2 ≤ d) (σ : ℂ ≃+* ℂ)

open Descent

variable (k : Subfield ℂ)

theorem classField_eq (a : Classes (relations d)) :
    classField k ((duality hd).dual a) = classField k a := by
  rw [classField_moduliField,classField_moduliField,moduli_eq hd]

theorem count_eq (a : Classes (relations d)) :
    count k ((duality hd).dual a) = count k a :=
  count_eq_of_field (classField_eq hd k a)

theorem form_of_fixed_law {H : HF} {a : Classes H} {x : Locus H}
    (ha : a = ofLaw x) (hf : ∀ σ, Fixes k ∅ σ → conjugate σ x.val = x.val) :
    HasForm k a := by
  subst a
  apply form_of_table (encodes_iff_tables.mp (encodes_law x))
  rintro _ ⟨i,rfl⟩
  apply fixed_iff_mem.mp
  intro τ hτ
  have he := coord_conjugate τ x.val
  rw [hf τ hτ] at he
  exact congrFun he.symm i

theorem forms_of_coefficients {t : ℕ → ℂ} (ht : ∀ i, t i ∈ k) :
    HasForm k (atRelation hd t) ∧ HasForm k (atOutput hd t) := by
  have he (τ) (hτ : Fixes k ∅ τ) : τ ∘ t = t := funext fun i ↦ hτ.1 _ (ht i)
  constructor
  · refine form_of_fixed_law k (relation_ofLaw hd t) fun τ hτ ↦ ?_
    exact (conjugate_relation hd τ t).trans (congrArg _ (he τ hτ))
  refine form_of_fixed_law k (output_ofLaw hd t) fun τ hτ ↦ ?_
  exact (conjugate_output hd τ t).trans (congrArg _ (he τ hτ))

theorem forms_of_entries {t : ℕ → ℂ} (ht : ∀ i, 0 < i → i ≤ d → t i ∈ k) :
    HasForm k (atRelation hd t) ∧ HasForm k (atOutput hd t) := by
  let v := fun i ↦ if 0 < i ∧ i ≤ d then t i else 0
  have hv : ∀ i, v i ∈ k := by
    intro i
    unfold v
    split
    · exact ht i (by tauto) (by tauto)
    exact k.zero_mem
  obtain ⟨hr,ho⟩ := scale_classes hd (t := t) (z := v) one_ne_zero
    (fun i hi hd ↦ by simp [v,hi,hd])
  rw [hr,ho]
  exact forms_of_coefficients hd k hv

end FiniteHilbert.BinaryForms
