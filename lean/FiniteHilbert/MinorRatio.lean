import FiniteHilbert.LocalMinorTest
import FiniteHilbert.OperatorMinors
import FiniteHilbert.PencilOperator
import FiniteHilbert.ShiftImage

/-! Read a pencil in the affine chart of its regular first member. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

theorem ratio_entry (h : Regular (tensor A) first) (x y : Vec n) (t z : ℂ) :
    h.pairing y (z • x - shift (op h) t x) = point (t+z) (-1) (tensor A x y) := by
  rw [shift_apply,h.pair,tensor_symm]
  rw [map_sub,map_sub,map_smul,map_smul,LinearMap.sub_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,map_sub,map_sub,map_smul,map_smul]
  rw [op,ratio_spec,point_apply]
  change z * tensor A x y 0 - (tensor A x y 1 - t * tensor A x y 0) = _
  ring

theorem ratio_minor (h : Regular (tensor A) first) (v w : Fin k → Vec n) (t z : ℂ) :
    Polynomial.eval z (operatorMinor (shift (op h) t) v (h.pairing ∘ w)) =
      minor A v w (point (t+z) (-1)) := by
  rw [eval_operatorMinor,minor]
  congr 1
  ext i b
  exact ratio_entry h _ _ _ _

end FiniteHilbert.SymSq.Minors
