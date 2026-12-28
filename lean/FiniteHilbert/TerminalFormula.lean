import FiniteHilbert.HigherFormula
import FiniteHilbert.QuadraticCriterion
import FiniteHilbert.QuadraticRange
import FiniteHilbert.TerminalThresholds

/-!
# The exact modality of every full-prefix terminal Hilbert function

For d ≥ 2 let N be the number of monomials of degree d on n letters,
q the output dimension and r = N-q the relation dimension.
The modality is max(0,qr+1-n²). No restriction on min(q,r) remains.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.Terminal.Flow FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem quadratic_above (hd : lastDegree H = 2) (hp : embDim H ^ 2 < r * lastSize H) :
    Saving H r 1 := by
  have hs := h.slots
  rw [hd] at hs
  rcases Quadrics.above_square hs hp with ⟨hm,hn⟩|⟨hm,hn⟩
  · exact h.pencil_bound hd hm (by omega)
  intro k x hx
  have := h.triple_test hd hn hm k x hx
  omega

theorem quadratic_formula (hd : lastDegree H = 2) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  rcases le_or_gt (r * lastSize H) (embDim H ^ 2) with hp|hp
  · exact h.small_exact hp
  exact h.saving_exact (h.quadratic_above hd hp) le_rfl

theorem formula :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) := by
  rcases h.degree.eq_or_lt with hd|hd
  · exact h.quadratic_formula hd.symm
  exact h.higher_formula hd

theorem atLeast_iff (m : ℕ) :
    ModalityAtLeast H m ↔ m ≤ r * lastSize H + 1 - embDim H ^ 2 := by
  refine ⟨?_,fun hm ↦ modalityAtLeast_mono hm h.formula.1⟩
  intro hm
  by_contra! he
  exact h.formula.2 (modalityAtLeast_mono he hm)

theorem exact_iff (m : ℕ) :
    ModalityExactly H m ↔ m = r * lastSize H + 1 - embDim H ^ 2 := by
  rw [ModalityExactly,h.atLeast_iff,h.atLeast_iff]
  omega

end FiniteHilbert.Terminal.Shape
