import FiniteHilbert.LongScalarDescent

/-! Coefficients of one reduced representative generate all the relative fields of moduli. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u v : Vec r}

variable (hd : 2 ≤ d) (hl : d < e)
variable {k : Subfield ℂ} {a : Classes (hilbert d e)} {p : ℂ[X]}

open IntermediateField

theorem coefficient_field (a : Classes (hilbert d e)) :
    ∃ p : ℂ[X], p.natDegree ≤ d-2 ∧ Reduced p ∧ a = atPolynomial hd hl.le p ∧
      ∀ k : Subfield ℂ, moduliField k a = (adjoin k (Set.range p.coeff)).toSubfield := by
  obtain ⟨p,hp,hr,ha,h⟩ := universal_polynomial hd hl a
  refine ⟨p,hp,hr,ha,fun k ↦ le_antisymm ?_ ?_⟩
  · apply moduliField_le_of_form (adjoin_contains_field_as_subfield _ _)
    exact (h _).mpr fun i ↦ subset_adjoin k _ ⟨i,rfl⟩
  change adjoin k _ ≤ adjoin k (Set.range (code a))
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact (h _).mp (descends hd hl k a) i

end FiniteHilbert.LongScalar
