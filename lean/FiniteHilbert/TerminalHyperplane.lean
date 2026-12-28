import FiniteHilbert.FlowBound
import FiniteHilbert.TerminalGeneric
import FiniteHilbert.TerminalArithmetic

/-!
# A bound on every smaller terminal orbit

Apply hyperplane restriction to the smaller of the relation space
and the dual equation space. The estimate is symmetric in r and q.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem below_peak {x : Classes H} (hx : x ∉ topLevel H) :
    fiberDimension x < embDim H ^ 2 - 1 :=
  (lt_of_le_of_ne (le_maxFiber x) hx).trans_le (h.peak.le.trans (min_le_right _ _))

theorem restriction_bound (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x + min r (lastSize H) * monomialCount (embDim H) (lastDegree H - 1) ≤
      r * lastSize H + min r (lastSize H) ^ 2 := by
  have he := h.below_peak hx
  rcases le_or_gt r (lastSize H) with hr|hr
  · have ht := Flow.hyperplane_bound h k he
    rwa [min_eq_left hr,sq,← mul_add,h.slots]
  let K := profile (embDim H) (lastDegree H) r
  have hk : lastSize K = r := last_size _ _ _
  have P : Paired H K :=
    (congrArg (fun F ↦ Paired F K) h.profile_eq).mpr
      (paired h.letters_pos h.degree h.positive_last (h.positive_last.trans hr) h.slots)
  have hs : fiberDimension (P.dual x) < embDim K ^ 2 - 1 := by
    rw [P.fiber_eq,← P.letters]
    exact he
  have hu := Flow.hyperplane_bound P.right k hs
  rw [P.count_eq,← P.letters,← P.degree,← h.slots,mul_add] at hu
  rw [min_eq_right hr.le,sq]
  rw [add_comm (lastSize H * lastSize H),mul_comm (lastSize H) r] at hu
  exact hu

theorem off_top_count (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x ≤ min r (lastSize H) *
      (monomialCount (embDim H) (lastDegree H) -
        monomialCount (embDim H) (lastDegree H - 1)) := by
  have he := h.restriction_bound k hx
  have hi : min r (lastSize H) * monomialCount (embDim H) (lastDegree H) =
      r * lastSize H + min r (lastSize H)^2 := by
    rw [← h.slots]
    rcases le_total r (lastSize H) with ht|ht
    · rw [min_eq_left ht]; ring
    rw [min_eq_right ht]; ring
  rw [Nat.mul_sub,hi]
  omega

end FiniteHilbert.Terminal.Shape
