import FiniteHilbert.ExactRank
import FiniteHilbert.PlaneDirections

/-! Rational evaluation and complex orbit rank. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

open Flow

def changeBase (x : Triple ℚ) : V := (x.1,x.2.1,x.2.2)

def Extends (f : Triple ℚ → ℚ) (F : V → ℂ) : Prop :=
  ∀ x, (f x:ℂ) = F (changeBase x)

theorem change_add (x y : Triple ℚ) :
    changeBase (x+y) = changeBase x + changeBase y := by
  simp [changeBase,Prod.ext_iff]

theorem change_sub (x y : Triple ℚ) :
    changeBase (x-y) = changeBase x - changeBase y := by
  simp [changeBase,Prod.ext_iff]

theorem change_axis (i : Fin 3) : changeBase (axis i) = axis i := by
  fin_cases i <;> simp [changeBase,axis]

theorem change_coord (x : Triple ℚ) (i : Fin 3) :
    (coordinate (R := ℚ) x i : ℂ) = coordinate (changeBase x) i := by
  fin_cases i <;> rfl

theorem change_grid (i : Fin 10) : changeBase (grid i) = grid i := by
  fin_cases i <;> dsimp [grid] <;> simp [changeBase]

theorem extends_make (c : Data ℚ) :
    Extends (polynomial c) (evaluate (make (ExactRank.extend c))) := by
  intro x
  rw [make_eval]
  simp [changeBase,ExactRank.extend,polynomial]

variable {f : Triple ℚ → ℚ} {F : V → ℂ} {z : W relH}

def slots : List (Slot 3) :=
  none :: (List.finRange 3).flatMap (fun i ↦ (List.finRange 3).map (fun j ↦ some (i,j)))

theorem mem_slots (s : Slot 3) : s ∈ slots := by
  rcases s with _ | ⟨i,j⟩
  · exact List.mem_cons_self ..
  simp [slots]

def row (f : Triple ℚ → ℚ) (s : Slot 3) : Data ℚ :=
  fun i ↦ direction f (grid i) s

def rowRank (f : Triple ℚ → ℚ) : ℕ := ExactRank.rows (ExactRank.cache (slots.map (row f)))

theorem direction_cast (h : Extends f F) (s : Slot 3) (x : Triple ℚ) :
    (direction (R := ℚ) f x s : ℂ) = direction F (changeBase x) s := by
  rcases s with _ | ⟨i,j⟩
  · exact h _
  unfold Extends at h
  simp only [direction,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,h,
    change_coord,change_add,change_sub,change_axis]

theorem row_cast (h : Extends f (evaluate z)) (s : Slot 3) :
    ExactRank.extend (row f s) = samples (column relShape z s) := by
  ext i
  rw [samples_apply,column_eval]
  unfold ExactRank.extend row
  rw [direction_cast h,change_grid]

theorem rank_correct (h : Extends f (evaluate z)) (hz : z ≠ 0) :
    rowRank f = fiberDimension (relShape.point hz) + 1 := by
  rw [rowRank,ExactRank.cache_eq,ExactRank.correct,ExactRank.space_of_rows slots mem_slots _
    (samples ∘ column relShape z) (row_cast h)]
  exact sampled_rank relShape samples samples_injective hz

end FiniteHilbert.TernaryCubic.Input
