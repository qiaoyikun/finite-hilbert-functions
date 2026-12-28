import FiniteHilbert.PlanePanel
import FiniteHilbert.RationalHessian

/-! Exact rational labels for the common diagram. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

inductive Label where
  | pure
  | double
  | concurrent
  | triangle
  | tangent
  | secant
  | cusp
  | regular (t : Option ℚ)
  deriving Repr, DecidableEq

noncomputable def Label.vertex : Label → Vertex
  | .pure => .pure
  | .double => .double
  | .concurrent => .concurrent
  | .triangle => .triangle
  | .tangent => .tangent
  | .secant => .secant
  | .cusp => .cusp
  | .regular t => .regular (t.map (fun x : ℚ ↦ (x:ℂ)))

theorem Label.injective : Function.Injective vertex := by
  intro l m
  cases l <;> cases m <;> simp [vertex]
  rename_i t s
  cases t <;> cases s <;> simp

def code (d : ℕ) : Option (Option ℚ) → Label
  | none =>
    if d = 3 then .pure else if d = 5 then .double else if d = 6 then .concurrent
    else if d = 7 then .tangent else .cusp
  | some t => if d = 7 then .triangle else if d = 8 then .secant else .regular t

def key (a b : ℚ) : Option (Option ℚ) :=
  if a = 0 ∧ b = 0 then none else some (if b = 0 then none else some (a^3/b^2))

noncomputable def castKey (k : Option (Option ℚ)) : Option (Option ℂ) :=
  k.map (Option.map (fun x : ℚ ↦ (x:ℂ)))

theorem key_cast (a b : ℚ) : castKey (key a b) = keyOf a b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [castKey,key,keyOf,parameter,ha,hb]

theorem code_correct {k : Option (Option ℚ)} {v : Vertex} (h : castKey k = v.key) :
    (code (rank v+1) k).vertex = v := by
  cases k <;> cases v <;> simp_all [code,rank,Vertex.key,castKey,Label.vertex]

end FiniteHilbert.TernaryCubic.Input
