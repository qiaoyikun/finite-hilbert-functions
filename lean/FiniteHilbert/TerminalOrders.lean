import FiniteHilbert.TerminalDescent
import FiniteHilbert.RationalForm

/-!
# Integral representatives are preserved by terminal duality
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

open Descent

theorem dual_rational_iff (a : Classes H) :
    HasForm ℚ (h.dual a) ↔ HasForm ℚ a := by
  rw [rational_iff_primeField,rational_iff_primeField,h.dual_form_iff]

theorem dual_integral_iff (a : Classes H) :
    HasForm ℤ (h.dual a) ↔ HasForm ℤ a := by
  rw [integral_iff_rational,integral_iff_rational,h.dual_rational_iff]

theorem dual_table_iff (a : Classes H) :
    (∃ S : SparseTable, S.Represents (h.dual a)) ↔ ∃ S : SparseTable, S.Represents a := by
  rw [← integral_iff_sparse,← integral_iff_sparse,h.dual_integral_iff]

end FiniteHilbert.Terminal.Paired
