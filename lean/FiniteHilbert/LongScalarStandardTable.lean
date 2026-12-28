import FiniteHilbert.LongScalarEffective
import FiniteHilbert.LongScalarIntegral

/-! One identical integral table for each complex class admitting a rational form. -/
open HilbertModality hiding X
open FiniteHilbert.Dense
namespace FiniteHilbert.LongScalar

variable {n d e : ℕ} {a b : ℕ → ℚ}
variable (hd : 2 ≤ d) (hl : d < e)


def standardReport (d e : ℕ) (a : ℕ → ℚ) := tableReport d e (canonical (d-2) a)

theorem standard_correct (a : ℕ → ℚ) :
    (standardReport d e a).table.Represents (atPolynomial hd hl.le (polynomial (d-2) a)) := by
  rw [← canonical_rational hd hl a]
  exact table_correct hd hl _

theorem standard_table_iff :
    (standardReport d e a).table = (standardReport d e b).table ↔
    atPolynomial hd hl.le (polynomial (d-2) a) =
      atPolynomial hd hl.le (polynomial (d-2) b) := by
  constructor
  · intro he
    have h := standard_correct hd hl a
    rw [he] at h
    exact h.unique (standard_correct hd hl b)
  intro h
  have he := canonical_eq.mpr ((standard_rational hd hl).mpr h)
  rw [standardReport,standardReport,he]

include hd hl in
theorem standard_table_exists (A : Classes (hilbert d e)) :
    Descent.HasForm ℤ A ↔ ∃ t : List ℚ, t.length = d-2+1 ∧
      (standardReport d e (entries t)).table.Represents A := by
  constructor
  · rw [Descent.integral_iff_rational,rational_polynomial hd hl]
    rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,standard_correct hd hl _⟩
  exact fun ⟨_,_,h⟩ ↦ Descent.hasForm_of_sparse h

end FiniteHilbert.LongScalar
