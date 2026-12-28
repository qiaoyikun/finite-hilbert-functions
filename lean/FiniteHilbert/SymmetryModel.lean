import FiniteHilbert.GridRigid
import FiniteHilbert.SmallRigid
import FiniteHilbert.TableSymmetry
import FiniteHilbert.OrderLengths
import FiniteHilbert.OrderCriterion

/-!
# Symmetry groups of all finite degeneration orders

All identifications of underlying orders are transported through the
normal-form isomorphisms. Composition corresponds to coordinatewise
exclusive or, including the rigid case with no bits.
-/

open HilbertModality
namespace FiniteHilbert.Symmetry

variable {H K : HF}

def rank : OrderShape → ℕ
  | .ladder t => if t = 1 then 1 else 0
  | .sevenShort | .sevenLong | .eightB => 1
  | .twelve => 3
  | _ => 0

theorem ranks (b : OrderShape) : rank b = 0 ∨ rank b = 1 ∨ rank b = 3 := by
  cases b <;> simp [rank]
  split <;> simp_all

noncomputable def canonical {l : ℕ} (b : OrderShape) (h : OrderShape.allowed l b) :
    Model b.diagram.V (rank b) := by
  cases b with
  | chain n => exact (rigid_chain n).model
  | ladder t =>
    by_cases ht : t = 1
    · subst t
      exact six.model.map OrderShape.five.symm
    have h₂ : 2 ≤ t := by simp only [OrderShape.allowed] at h; omega
    have hr : rank (.ladder t) = 0 := by rw [rank,if_neg ht]
    rw [hr]
    exact (rigid_ladder t h₂).model
  | triangle t => exact (rigid_triangle t h.1).model
  | sevenShort => exact sevenShort.model
  | sevenLong => exact sevenLong.model
  | eightB => exact eight.model
  | eightC => exact rigid_eight.model
  | pencil => exact rigid_pencil.model
  | nineTail => exact rigid_nine.model
  | layers m => exact (rigid_layers m).model
  | twelve => exact twelve.model

noncomputable def model (r : Row H) : Model (Classes H) (rank r.orderShape) :=
  (canonical _ (OrderShape.allowed_row r)).map (r.orderIso.trans r.iso)

theorem size (r : Row H) : Nat.card (Classes H ≃o Classes H) = 2^rank r.orderShape :=
  (model r).size

theorem possible_sizes (r : Row H) :
    let n := Nat.card (Classes H ≃o Classes H)
    n = 1 ∨ n = 2 ∨ n = 8 := by
  rw [size r]
  rcases ranks r.orderShape with h|h|h <;> rw [h] <;> decide

theorem number (r : Row H) (s : Row K) :
    Nat.card (Classes H ≃o Classes K) =
      if r.orderShape = s.orderShape then 2^rank r.orderShape else 0 := by
  split
  · rename_i h
    exact (model r).number (OrderShape.realize r s h)
  rename_i h
  haveI : IsEmpty (Classes H ≃o Classes K) :=
    not_nonempty_iff.mp (mt (OrderShape.shape_iff r s).mp h)
  exact Nat.card_of_isEmpty

end FiniteHilbert.Symmetry
