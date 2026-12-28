import FiniteHilbert.TerminalRestriction
import FiniteHilbert.RestrictionNumbers

/-!
# Several cubic equations

Here R is the dimension of the quadrics. The criterion applies for
2 ≤ m ≤ R-2 and is strict in at least four variables.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem cubic_restriction (hd : lastDegree H = 3) (hn : 3 ≤ embDim H)
    (hm : 2 ≤ min r (lastSize H))
    (hr : min r (lastSize H) + 2 ≤ monomialCount (embDim H) 2) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  apply h.restriction_exact
  rw [hd,show 3-1 = (2 : ℕ) by rfl]
  have := Flow.cubic_cut hm hr
  omega

theorem cubic_strict (hd : lastDegree H = 3) (hn : 4 ≤ embDim H)
    (hm : 2 ≤ min r (lastSize H))
    (hr : min r (lastSize H) + 2 ≤ monomialCount (embDim H) 2)
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  refine h.restriction_strict ?_ k hx
  rw [hd,show 3-1 = (2 : ℕ) by rfl]
  have := Flow.cubic_cut hm hr
  omega

end FiniteHilbert.Terminal.Shape
