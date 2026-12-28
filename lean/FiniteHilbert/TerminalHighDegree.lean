import FiniteHilbert.TerminalRestriction
import FiniteHilbert.RestrictionNumbers

/-!
# Exact modality in higher degrees

In degree at least four the restriction argument applies as long as
the smaller last dimension is below the preceding full dimension.
This is automatic for d ≥ n, even at the middle of the Grassmannian.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem higher_cut (hd : 4 ≤ lastDegree H) (hr : 0 < r)
    (hm : min r (lastSize H) < monomialCount (embDim H) (lastDegree H-1)) :
    embDim H ^ 2 + min r (lastSize H)^2 ≤
      min r (lastSize H) * monomialCount (embDim H) (lastDegree H - 1) + 1 := by
  have hn := two_letters h.letters_pos h.positive_last hr h.slots
  have hs := Flow.previous_large hn hd
  have he := Flow.inner_product (show 1 ≤ min r (lastSize H) from
    le_min hr h.positive_last) hm
  rw [one_mul,one_pow] at he
  omega

theorem higher_modality (hd : 4 ≤ lastDegree H)
    (hm : min r (lastSize H) < monomialCount (embDim H) (lastDegree H-1)) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  rcases Nat.eq_zero_or_pos r with hr|hr
  · subst r
    have he : 0 * lastSize H < embDim H ^ 2 := by
      rw [zero_mul]
      have := h.letters_pos
      positivity
    rw [Nat.sub_eq_zero_of_le he]
    exact h.zero_iff.mpr he
  exact h.restriction_exact (h.higher_cut hd hr hm)

theorem high_degree (hd : 4 ≤ lastDegree H) (hn : embDim H ≤ lastDegree H) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) :=
  h.higher_modality hd (Flow.smaller_lt h.letters_pos hn h.slots)

theorem single_equation (hd : 4 ≤ lastDegree H) (hm : min r (lastSize H) = 1) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  have hn := two_letters h.letters_pos h.positive_last (by omega) h.slots
  apply h.higher_modality hd
  rw [hm]
  exact (show 1 < embDim H ^ 2 by nlinarith).trans_le (Flow.previous_large hn hd)

theorem higher_strict (hn : 3 ≤ embDim H) (hd : 4 ≤ lastDegree H) (hr : 0 < r)
    (hm : min r (lastSize H) < monomialCount (embDim H) (lastDegree H-1))
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  refine h.restriction_strict ?_ k hx
  have hs := Flow.previous_strict hn hd
  have he := Flow.inner_product (show 1 ≤ min r (lastSize H) from
    le_min hr h.positive_last) hm
  rw [one_mul,one_pow] at he
  omega

end FiniteHilbert.Terminal.Shape
