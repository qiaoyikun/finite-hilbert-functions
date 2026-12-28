import FiniteHilbert.Recognize
import FiniteHilbert.RowListing
import FiniteHilbert.Graph

open HilbertModality
namespace FiniteHilbert.Calculator

/-!
# An executable version of the classification

The cardinality-only query does not construct the adjacency list. Use
`solve` to obtain the graph, with the row and the number of components.
Theorems about both functions are in CalculatorCorrect.
-/

inductive Style where
  | plain | ladder | triangle | layers
  deriving Repr, DecidableEq

structure Result where
  row : String
  style : Style
  counts : ℕ × ℕ
  components : ℕ
  graph : Table
  deriving Repr, DecidableEq

inductive Answer where
  | empty
  | continuum
  | finite (result : Result)
  deriving Repr, DecidableEq

variable {H : HF}

def rowName : Row H → String
  | .field => "field"
  | .f1 .. => "F1"
  | .f2 .. => "F2"
  | .f3 .. => "F3"
  | .f4zero .. | .f4one .. | .f4long .. => "F4"
  | .f5 .. => "F5"
  | .f6 .. => "F6"
  | .f7short | .f7long .. => "F7"
  | .f8a | .f8b | .f8c => "F8"
  | .f9zero | .f9tail .. => "F9"
  | .f10 .. => "F10"
  | .f11a | .f11b => "F11"
  | .f12 .. => "F12"

def style : Row H → Style
  | .f4one .. => .ladder
  | .f4long .. => .triangle
  | .f10 .. => .layers
  | _ => .plain

def result (r : Row H) : Result :=
  ⟨rowName r,style r,r.numbers,r.peaks,(listRow r).table⟩

def solve (H : HF) : Answer :=
  match row? H with
  | some r => .finite (result r)
  | none => if admissibleTest H then .continuum else .empty

/-- A pair of numbers for the nonempty finite cases. -/
def counts? (H : HF) : Option (ℕ × ℕ) := (row? H).map Row.numbers

def render (s : Style) (k : Key) : String :=
  let t := k.2.elim toString id
  match s with
  | .plain => t
  | .ladder => (if k.1 = 0 then "U" else "V") ++ t
  | .triangle => "(" ++ toString (k.1+1) ++ "," ++ t ++ ")"
  | .layers => toString (k.1+2) ++ ":" ++ t

def Result.adjacency (r : Result) : List (String × List String) :=
  r.graph.map fun v ↦ (render r.style v.1, v.2.map (render r.style))

def Answer.describe : Answer → String
  | .empty => "No such algebra."
  | .continuum => "Continuum many classes."
  | .finite r =>
    let heading := s!"{r.row}   classes {r.counts.1}   covers {r.counts.2}   components {r.components}"
    let lines := r.adjacency.map fun (x,ys) ↦
      if ys.isEmpty then x else x ++ " -> " ++ String.intercalate "  " ys
    String.intercalate "\n" (heading :: lines)

end FiniteHilbert.Calculator
