import FiniteHilbert.ClassLoss
import FiniteHilbert.TerminalHyperplane

/-!
# The invariant-plane estimate on either side of terminal duality

The bound can be used simultaneously with the restriction estimate.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r l : ℕ} (h : Shape H r)
include h

theorem off_top_loss (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H)
    (hl : 2*l ≤ monomialCount (embDim H) (lastDegree H - 1) + 1) :
    count k x + l * min r (lastSize H) ≤ r * lastSize H + l^2/2 := by
  have he := h.below_peak hx
  rcases le_or_gt r (lastSize H) with hr|hr
  · rw [min_eq_left hr]
    exact Flow.class_loss h k hr he hl
  let K := profile (embDim H) (lastDegree H) r
  have hk : lastSize K = r := last_size _ _ _
  have P : Paired H K :=
    (congrArg (fun F ↦ Paired F K) h.profile_eq).mpr
      (paired h.letters_pos h.degree h.positive_last (h.positive_last.trans hr) h.slots)
  have hs : fiberDimension (P.dual x) < embDim K ^ 2 - 1 := by
    rw [P.fiber_eq,← P.letters]
    exact he
  have hu := Flow.class_loss P.right k (hr.le.trans_eq hk.symm) hs
    (l := l) (by rw [← P.letters,← P.degree]; exact hl)
  rw [P.count_eq,hk,mul_comm (lastSize H) r] at hu
  rw [min_eq_right hr.le]
  exact hu

theorem loss_exact (hl : 2*l ≤ monomialCount (embDim H) (lastDegree H - 1) + 1)
    (hc : embDim H ^ 2 + l^2/2 ≤ l * min r (lastSize H) + 1) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  letI := prime_countable
  refine ⟨h.deficit,(atMost_iff ⊥ _ _).mpr fun x ↦ (count_le_iff _ _).mp ?_⟩
  by_cases hx : x ∈ topLevel H
  · exact h.upper_on_open ⊥ hx
  have := h.off_top_loss ⊥ hx hl
  omega

theorem loss_strict (hl : 2*l ≤ monomialCount (embDim H) (lastDegree H - 1) + 1)
    (hc : embDim H ^ 2 + l^2/2 ≤ l * min r (lastSize H))
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 := by
  have := h.off_top_loss k hx hl
  omega

end FiniteHilbert.Terminal.Shape
