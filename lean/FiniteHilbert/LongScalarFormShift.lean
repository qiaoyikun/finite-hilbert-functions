import FiniteHilbert.LongScalarCoefficientField
import FiniteHilbert.LongScalarShift

/-! Changing the tail length preserves descent over every subfield. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u v : Vec r}

variable (hd : 2 ≤ d) (hl : d < e)
variable {k : Subfield ℂ} {a : Classes (hilbert d e)} {p : ℂ[X]}

open FiniteHilbert.Descent

variable {f : ℕ} (hf : d < f)

theorem form_shift (k : Subfield ℂ) (a : Classes (hilbert d e)) :
    HasForm k (orderIso hd hl hf a) ↔ HasForm k a := by
  rw [form_iff_moduli hd hf,form_iff_moduli hd hl,moduli_shift]

theorem rational_shift (a : Classes (hilbert d e)) :
    HasForm ℚ (orderIso hd hl hf a) ↔ HasForm ℚ a := by
  rw [rational_iff_primeField,rational_iff_primeField,form_shift]

theorem integral_shift (a : Classes (hilbert d e)) :
    HasForm ℤ (orderIso hd hl hf a) ↔ HasForm ℤ a := by
  rw [integral_iff_rational,integral_iff_rational,rational_shift]

end FiniteHilbert.LongScalar
