import FiniteHilbert.Rows
import Mathlib.Tactic.FinCases

/-!
# Canonical orders for finite Hilbert functions

Erase the parameters that do not change the order. Two entries of the
small tables have to be identified with members of infinite families.
The two binary rows at t = 1 already have definitionally equal orders.
-/

open HilbertModality
namespace FiniteHilbert

inductive OrderShape where
  | chain (n : ℕ)
  | ladder (t : ℕ)
  | triangle (t : ℕ)
  | sevenShort
  | sevenLong
  | eightB
  | eightC
  | pencil
  | nineTail
  | layers (m : ℕ)
  | twelve
  deriving DecidableEq, Repr

def Row.orderShape {H : HF} : Row H → OrderShape
  | .field | .f1 .. => .chain 1
  | .f2 n _ _ _ | .f3 n _ => .chain n
  | .f4zero t _ => .chain (t+1)
  | .f4one t _ => .ladder t
  | .f4long t _ _ _ => if t = 1 then .ladder 1 else .triangle t
  | .f5 .. | .f8a => .chain 3
  | .f6 .. => .ladder 1
  | .f7short => .sevenShort
  | .f7long .. => .sevenLong
  | .f8b => .eightB
  | .f8c => .eightC
  | .f9zero | .f11a => .pencil
  | .f9tail .. => .nineTail
  | .f10 m _ => .layers m
  | .f11b => .chain 7
  | .f12 .. => .twelve

noncomputable section

def OrderShape.diagram : OrderShape → Diagram
  | .chain n => .of (Fin n)
  | .ladder t => (Binary.ladder t).toDiagram
  | .triangle t => (Binary.triangle t).toDiagram
  | .sevenShort => .of Fixed.f7short.Vertex
  | .sevenLong => .of Fixed.f7long.Vertex
  | .eightB => .of Fixed.f8_2.Vertex
  | .eightC => .of Fixed.f8_3.Vertex
  | .pencil => .of Fixed.pencils.Vertex
  | .nineTail => .of Fixed.f9tail.Vertex
  | .layers m => (Ternary.layers m).toDiagram
  | .twelve => .of Fixed.f12.Vertex

/-- F8 with one final three is a chain, in reverse table order. -/
def OrderShape.three : Fin 3 ≃o Fixed.f8_1.Vertex where
  toEquiv := Fin.revPerm.trans Fixed.f8_1.enum
  map_rel_iff' := by
    have h : ∀ i j : Fin 3, (i.rev = j.rev ∨ i.rev ∈ Fixed.f8_1.below j.rev) ↔ i ≤ j :=
      by decide
    exact fun {i j} ↦ h i j

private def fiveIndex : Glue (Binary.step 1) → Fin 5
  | .upper i => ![1,0] i
  | .lower i => ![4,3,2] i

private def fivePoint : Fin 5 → Glue (Binary.step 1) :=
  ![.upper 1, .upper 0, .lower 2, .lower 1, .lower 0]

/-- F6 and the smallest positive-tail F4 order have the same five vertices. -/
def OrderShape.five : (Binary.ladder 1).V ≃o Fixed.f6.Vertex where
  toEquiv := Equiv.trans (show Glue (Binary.step 1) ≃ Fin 5 from
    { toFun := fiveIndex
      invFun := fivePoint
      left_inv := by
        rintro (i|i) <;> fin_cases i <;> rfl
      right_inv := by exact (by decide : ∀ i : Fin 5, fiveIndex (fivePoint i) = i) })
    Fixed.f6.enum
  map_rel_iff' := by
    let R := fun x y ↦ fiveIndex x = fiveIndex y ∨ fiveIndex x ∈ Fixed.f6.below (fiveIndex y)
    rintro (i|i) (j|j)
    · exact (by decide +revert : ∀ i j : Fin 2, R (.upper i) (.upper j) ↔ i ≤ j) i j
    · exact (by decide +revert : ∀ (i : Fin 2) (j : Fin 3), R (.upper i) (.lower j) ↔ False) i j
    · exact (by decide +revert : ∀ (i : Fin 3) (j : Fin 2), R (.lower i) (.upper j) ↔ i ≤ j.succ) i j
    · exact (by decide +revert : ∀ i j : Fin 3, R (.lower i) (.lower j) ↔ i ≤ j) i j

/-- The finite table, with every repeated order represented just once. -/
def Row.orderIso {H : HF} (r : Row H) : r.orderShape.diagram.V ≃o r.diagram.V := by
  cases r
  case f8a => exact OrderShape.three
  case f6 => exact OrderShape.five
  case f4long t s ht hs =>
    by_cases h : t = 1
    · subst t
      exact OrderIso.refl _
    · rw [orderShape, if_neg h]
      exact OrderIso.refl _
  all_goals exact OrderIso.refl _

end

end FiniteHilbert
