import FiniteHilbert.Recognize

/-! Maximal chain lengths without constructing the diagram. -/

open HilbertModality
namespace FiniteHilbert

def PencilFunction (H : HF) : Prop := H = [1,3,2] ∨ H = [1,3,4]

namespace Row

variable {H : HF}

/-- All possible numbers of arrows from a maximal to a minimal orbit. -/
def heights : Row H → List ℕ
  | .field | .f1 .. => [0]
  | .f2 n _ _ _ | .f3 n _ => [n-1]
  | .f4zero t _ => [t]
  | .f4one t _ => [t+2]
  | .f4long t _ _ _ => [2*t+1]
  | .f5 .. | .f8a => [2]
  | .f6 .. => [3]
  | .f7short | .f7long .. => [5]
  | .f8b => [4]
  | .f8c | .f11b | .f12 .. => [6]
  | .f9zero | .f11a => [4,5]
  | .f9tail .. => [5,6]
  | .f10 m _ => [m+6]

end Row

namespace Calculator

structure ChainData where
  lengths : List ℕ
  ranked : Bool
  deriving Repr, DecidableEq

def chains? (H : HF) : Option ChainData :=
  (row? H).map fun r ↦ ⟨r.heights,decide (H ≠ [1,3,2] ∧ H ≠ [1,3,4])⟩

end Calculator
end FiniteHilbert
