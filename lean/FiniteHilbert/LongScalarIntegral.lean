import FiniteHilbert.LongScalarTable
import FiniteHilbert.LongScalarDescent

/-! The integral tables obtained from rational polynomials cover exactly the integral classes. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u v : Vec r}

variable (hd : 2 ≤ d) (hl : d < e)
variable {k : Subfield ℂ} {a : Classes (hilbert d e)} {p : ℂ[X]}

open Descent

def entries (t : List ℚ) (i : ℕ) := t.getD i 0

theorem rational_polynomial (a : Classes (hilbert d e)) :
    HasForm ℚ a ↔ ∃ t : List ℚ, t.length = d-2+1 ∧
      a = atPolynomial hd hl.le (polynomial (d-2) (entries t)) := by
  constructor
  · rw [rational_iff_primeField]
    intro h
    obtain ⟨p,hp,_,ha,H⟩ := universal_polynomial hd hl a
    have hs (i : ℕ) : ∃ x : ℚ, p.coeff i = (x : ℂ) := by
      obtain ⟨x,hx⟩ := (H _).mp h i
      exact ⟨x,hx.symm⟩
    choose t ht using hs
    let s := List.ofFn fun i : Fin (d-2+1) ↦ t i
    refine ⟨s,List.length_ofFn,ha.trans (congrArg _ (polynomial_of_coeff hp ?_))⟩
    intro i hi
    have hh : i < d-2+1 := by omega
    simp only [entries,s,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hh,
      Option.getD_some]
    exact ht i
  rintro ⟨t,_,rfl⟩
  exact (hasForm_of_sparse (table_correct hd hl (entries t))).extend ℚ

include hd hl in
theorem integral_reports (a : Classes (hilbert d e)) :
    HasForm ℤ a ↔ ∃ t : List ℚ, t.length = d-2+1 ∧
      (tableReport d e (entries t)).table.Represents a := by
  constructor
  · rw [integral_iff_rational,rational_polynomial hd hl]
    rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,table_correct hd hl _⟩
  exact fun ⟨_,_,h⟩ ↦ hasForm_of_sparse h

end FiniteHilbert.LongScalar
