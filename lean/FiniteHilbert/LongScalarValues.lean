import FiniteHilbert.LongScalarCoordinates
import FiniteHilbert.InvariantCoordinates

/-! Exact fields of moduli and parameter counts from the canonical list. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Dense FiniteHilbert.Weights
namespace FiniteHilbert.LongScalar

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n r l d e : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {u : Vec r} {v : Vec l}

open FiniteHilbert.Parameters
variable (hd : 2 ≤ d) (hl : d < e)


variable (k : Subfield ℂ) (A : Classes (hilbert d e))

theorem coordinate_twists : RespectsTwists k (coordinates hd hl) :=
  fun σ _ ↦ twist_coordinates hd hl σ

theorem moduli_coordinates :
    moduliField k A = (IntermediateField.adjoin k (Set.range (coordinates hd hl A))).toSubfield :=
  ((coordinate_twists hd hl k).valueField_eq (coordinates_injective hd hl) A).symm

theorem count_coordinates :
    count k A = trSize k (Set.range (coordinates hd hl A)) := by
  have h : {B | coordinates hd hl B = coordinates hd hl A} = {A} := by
    ext B
    exact (coordinates_injective hd hl).eq_iff
  exact ((coordinate_twists hd hl k).rank (a := A) (by rw [h]; exact Set.finite_singleton _)).symm

theorem field_coordinates :
    classField k A = fieldOf k (Set.range (coordinates hd hl A)) := by
  rw [classField_moduliField,moduli_coordinates hd hl,fieldOf_adjoin]

end FiniteHilbert.LongScalar
