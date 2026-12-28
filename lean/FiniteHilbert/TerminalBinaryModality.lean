import FiniteHilbert.TerminalFiniteOrders
import FiniteHilbert.BinarySubspaces

/-!
# Exact modality in embedding dimension two

The dimension difference on the open stratum is the modality for every
last-layer size. No classification of binary subspaces is required.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem binary_modality (hn : embDim H = 2) :
    ModalityExactly H (r * lastSize H - 3) := by
  by_cases hb : 4 ≤ r * lastSize H
  · exact h.binary_exact hn hb
  rw [Nat.sub_eq_zero_of_le (by omega : r * lastSize H ≤ 3)]
  exact h.zero_iff.mpr (by rw [hn]; omega)

end FiniteHilbert.Terminal.Shape
