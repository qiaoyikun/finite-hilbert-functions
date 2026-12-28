import FiniteHilbert.PolarDescent
import FiniteHilbert.RationalForm

/-! The quadratic polarities preserve integral representability in all ranks. -/
open HilbertModality FiniteHilbert.Descent
namespace FiniteHilbert.SymSq.DualPair

variable {n q r : ℕ} {a : Classes [1,n,q]} {b : Classes [1,n,r]}

theorem rational_iff (h : DualPair a b) : HasForm ℚ a ↔ HasForm ℚ b := by
  rw [rational_iff_primeField,rational_iff_primeField,h.form_iff]

theorem integral_iff (h : DualPair a b) : HasForm ℤ a ↔ HasForm ℤ b := by
  rw [integral_iff_rational,integral_iff_rational,h.rational_iff]

theorem table_iff (h : DualPair a b) :
    (∃ T : IntegralTable, T.Represents a) ↔ ∃ T : IntegralTable, T.Represents b := by
  rw [← integral_iff_table,← integral_iff_table,h.integral_iff]

end FiniteHilbert.SymSq.DualPair
