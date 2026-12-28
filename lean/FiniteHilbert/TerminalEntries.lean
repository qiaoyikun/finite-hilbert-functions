import FiniteHilbert.TerminalShifts
import FiniteHilbert.TerminalNumerics

/-!
# Recovering a paired Hilbert function from one size

The constant rank defect determines all the tail sums. Hence
the last entry and the radical dimension detect a self-pair.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

include h

theorem emb_positive : 0 < embDim H := h.left.letters_pos

theorem length_eq : H.length = K.length := by
  have he := h.degree
  have ht := h.left.degree
  unfold lastDegree at he ht
  omega

theorem entries_iff : H = K ↔ lastSize H = lastSize K := by
  refine ⟨fun he ↦ congrArg lastSize he,fun he ↦ ?_⟩
  exact h.left.profile_eq.trans (by rw [h.letters,h.degree,he]; exact h.right.profile_eq.symm)

theorem radical_iff : H = K ↔ radicalDim H = radicalDim K := by
  have := h.radical_sum
  rw [h.entries_iff]
  omega

end FiniteHilbert.Terminal.Paired
