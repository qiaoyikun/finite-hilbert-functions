import FiniteHilbert.BinaryFields
import FiniteHilbert.BinarySplitInput
import FiniteHilbert.LongScalarRoots
import FiniteHilbert.ConjugateDegree

/-!
# The coefficient field of a monic split binary form

The coefficients are those of the product of the factors X + uᵢ.
An automorphism over the base fixes this field exactly when it
permutes the list up to repetition.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Polynomial
variable {L : Subfield ℂ} {σ : ℂ ≃+* ℂ}

def coefficientField (k : Subfield ℂ) (u : Vec d) : Subfield ℂ :=
  (IntermediateField.adjoin k (Set.range (LongScalar.split (-u)).coeff)).toSubfield

theorem base_le_coefficientField (k : Subfield ℂ) (u : Vec d) : k ≤ coefficientField k u :=
  fun x hx ↦ (IntermediateField.adjoin k _).algebraMap_mem ⟨x,hx⟩

theorem splitParameters_mem (k : Subfield ℂ) (u : Vec d) (r : ℕ) :
    splitParameters u r ∈ coefficientField k u := by
  refine Subfield.div_mem _ ?_ (natCast_mem _ _)
  have he := expandFactors_coeff (RingHom.id ℂ) (List.ofFn u) (d-r)
  rw [List.map_ofFn,List.prod_ofFn] at he
  apply IntermediateField.subset_adjoin k _
  refine ⟨d-r,?_⟩
  simpa [LongScalar.split,Function.comp_def] using he.symm

theorem coefficientField_forms (hd : 2 ≤ d) (k : Subfield ℂ) (u : Vec d) :
    HasForm (coefficientField k u) ((relationDiagram hd).map u) ∧
    HasForm (coefficientField k u) ((outputDiagram hd).map u) := by
  have he := split_vertices hd (RingHom.id ℂ) u
  have hr : atRelation hd (splitParameters u) = (relationDiagram hd).map u := he.1
  have ho : atOutput hd (splitParameters u) = (outputDiagram hd).map u := he.2
  rw [← hr,← ho]
  exact forms_of_coefficients hd _ (splitParameters_mem k u)

theorem moduli_le_coefficients (hd : 2 ≤ d) (k : Subfield ℂ) (u : Vec d) :
    moduliField k ((relationDiagram hd).map u) ≤ coefficientField k u :=
  moduliField_le_of_form (base_le_coefficientField k u) (coefficientField_forms hd k u).1


theorem split_conjugate (σ : ℂ ≃+* ℂ) (u : Vec d) :
    (LongScalar.split (-u)).map σ.toRingHom = LongScalar.split (-(σ ∘ u)) := by
  simp [LongScalar.split,Polynomial.map_prod]

theorem fixes_coefficientField :
    Fixes (coefficientField k u) ∅ σ ↔
      Fixes k ∅ σ ∧ ∃ π : Equiv.Perm (Fin d), σ ∘ u = u ∘ π := by
  rw [coefficientField,fixes_adjoin_iff]
  have he : (∀ z ∈ Set.range (LongScalar.split (-u)).coeff, σ z = z) ↔
      LongScalar.split (-(σ ∘ u)) = LongScalar.split (-u) := by
    rw [← split_conjugate]
    constructor
    · intro h
      ext j
      rw [coeff_map]
      exact h _ ⟨j,rfl⟩
    rintro h _ ⟨j,rfl⟩
    simpa only [coeff_map] using congrArg (fun p : ℂ[X] ↦ p.coeff j) h
  rw [Fixes,he]
  constructor
  · rintro ⟨hf,hs⟩
    obtain ⟨π,hπ⟩ := LongScalar.split_eq hs
    exact ⟨⟨hf,by simp⟩,π,neg_injective (show -(σ ∘ u) = -(u ∘ π) from hπ)⟩
  rintro ⟨hf,π,hπ⟩
  rw [hπ]
  exact ⟨hf.1,LongScalar.split_perm (-u) π⟩

end FiniteHilbert.BinaryForms
