import FiniteHilbert.LongScalarCoefficients
import FiniteHilbert.ScalarTableZ

/-! An integral product table for every rational polynomial, including the zero polynomial. -/
open HilbertModality hiding X
namespace FiniteHilbert.LongScalar

variable {d e n i : ℕ}


structure TableReport where
  factor : ℕ
  scaled : List ℤ
  table : SparseTable

def tableReport (d e : ℕ) (a : ℕ → ℚ) : TableReport :=
  let n := d-2
  let m := multiplier n a
  let z := fun i ↦ integralEntry m (divided n a i)
  let c := fun q ↦ if q < 2 then 0 else z (q-2)
  ⟨m,List.ofFn fun i : Fin (n+1) ↦ z i,(ScalarTail.tableZ e d c).sparse⟩

theorem table_correct (hd : 2 ≤ d) (hl : d < e) (a : ℕ → ℚ) :
    (tableReport d e a).table.Represents (atPolynomial hd hl.le (polynomial (d-2) a)) := by
  rw [integer_model hd hl]
  let z := integralRows (d-2) a
  let t : ScalarTail.Coeff := fun i ↦ z i
  let c : ℕ → ℤ := fun q ↦ if q < 2 then 0 else z (q-2)
  have hc (q) : (c q : ℂ) = rows t q := by simp [c,rows,t]
  exact (ScalarTail.tableZ_correct (frame hd hl.le) c (rows t) hc
    (model hd hl.le t).property).sparse

theorem report_factor (d e : ℕ) (a : ℕ → ℚ) :
    (tableReport d e a).factor ≠ 0 := multiplier_ne _ _

theorem report_entry (d e : ℕ) (a : ℕ → ℚ) (i : ℕ) (hi : i ≤ d-2) :
    ((tableReport d e a).scaled.getD i 0 : ℂ) =
      (tableReport d e a).factor * (divided (d-2) a i : ℂ) := by
  have h : i < d-2+1 := by omega
  simp only [tableReport,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos h,
    Option.getD_some]
  exact integralRows_cast a hi

end FiniteHilbert.LongScalar
