import FiniteHilbert.WrittenRegularDiagram
import FiniteHilbert.SimpleSmallCounts

/-! All eight encoded rows for every simple quaternary pencil. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}
variable {c : RegCommand}

open Four

def simpleFour := RegCommand.simple 4 (by decide)

theorem simpleFour_rows :
    simpleFour.rows = [
      ([],[ [[1],[3]] ]),
      ([[1],[1,1,1]], [ [[2,1,1]] ]),
      ([[1],[2,1]], [ [[3,1]], [[1],[1,1,1]] ]),
      ([[1],[3]], [ [[4]], [[1],[2,1]] ]),
      ([[2,1,1]], []),
      ([[3,1]], [ [[2,2]] ]),
      ([[2,2]], [ [[2,1,1]] ]),
      ([[4]], [ [[3,1]] ])] := by decide

theorem generic_written (t : Parameter) :
    WrittenDiagram simpleFour (generic t) (regularBelow (generic t)) := by
  have hu := (roots_of_parameter t).choose_spec.1
  exact RegCommand.written (c := simpleFour) ⟨_,hu,simple_represents hu⟩

end FiniteHilbert.Segre.Collision
