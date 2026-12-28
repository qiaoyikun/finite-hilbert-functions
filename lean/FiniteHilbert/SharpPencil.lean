import FiniteHilbert.TwoCenters
import FiniteHilbert.QuadraticCriterion

/-!
# Pencils on five or more letters and an independent four-letter upper bound
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.Terminal.Flow FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem reflected_pencil {b : ℕ} (hd : lastDegree H = 2)
    (hm : min r (lastSize H) = 2) (hn : 5 ≤ embDim H + 2*b) :
    Saving H r b := by
  apply h.pencil_test hd hm
  intro T _ t s
  have := Quadrics.adjacent_cost hd h.degree h.letters_pos ⊥ T t s
  omega

theorem pencil_formula (hd : lastDegree H = 2)
    (hm : min r (lastSize H) = 2) (hn : 3 ≤ embDim H) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) :=
  h.saving_exact (h.reflected_pencil (b := 1) hd hm (by omega)) le_rfl

theorem pencil_strict (hd : lastDegree H = 2)
    (hm : min r (lastSize H) = 2) (hn : 5 ≤ embDim H) :
    Saving H r 0 := h.reflected_pencil hd hm (by omega)

end FiniteHilbert.Terminal.Shape
