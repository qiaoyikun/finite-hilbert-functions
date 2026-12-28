import FiniteHilbert.DirectTerminal
import FiniteHilbert.FourPencilBoundary

/-!
# A strict parameter drop for every infinite terminal diagram

Write g = qr+1-n². Every class outside the largest orbits has at
most g-1 parameters. Consequently the classes with g parameters
are exactly the ones with dense field conjugates.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.Terminal.Flow FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem strict_saving (hp : embDim H ^ 2 ≤ r * lastSize H) : Saving H r 0 := by
  by_cases he : lastDegree H = 2 ∧ embDim H = 4 ∧ min r (lastSize H) = 2
  · exact h.four_test he.1 he.2.1 he.2.2
  exact h.direct_boundary hp he

theorem full_boundary (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) {x : Classes H} (hx : x ∉ topLevel H) :
    count k x < r * lastSize H + 1 - embDim H ^ 2 :=
  h.saving_boundary (h.strict_saving hp) k hx

theorem full_dense (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) (x : Classes H) :
    Dense (classOrbit k x) ↔ count k x = r * lastSize H + 1 - embDim H ^ 2 :=
  h.saving_dense (h.strict_saving hp) k x

theorem maximal_count_top (hp : embDim H ^ 2 ≤ r * lastSize H)
    (k : Subfield ℂ) {x : Classes H}
    (hx : count k x = r * lastSize H + 1 - embDim H ^ 2) :
    x ∈ topLevel H := by
  by_contra he
  exact (h.full_boundary hp k he).ne hx

theorem positive_exact (hp : embDim H ^ 2 ≤ r * lastSize H) :
    ModalityExactly H (r * lastSize H + 1 - embDim H ^ 2) :=
  h.saving_exact (h.strict_saving hp) (by decide)

end FiniteHilbert.Terminal.Shape
