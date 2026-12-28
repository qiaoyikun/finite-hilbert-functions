import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Clearing denominators, with no search for a common multiple. -/
namespace FiniteHilbert.TernaryCubic.Input

variable {n : ℕ}

def denom (c : Fin n → ℚ) : ℕ := ∏ i, (c i).den

def clear (c : Fin n → ℚ) (i : Fin n) : ℤ :=
  (c i).num * ↑(∏ j ∈ Finset.univ.erase i, (c j).den)

theorem denom_pos (c : Fin n → ℚ) : 0 < denom c :=
  Finset.prod_pos fun _ _ ↦ Rat.den_pos _

theorem clear_cast (c : Fin n → ℚ) (i : Fin n) :
    (clear c i : ℂ) = (denom c : ℂ) * (c i : ℂ) := by
  have hn : ((c i).den : ℂ) ≠ 0 := by exact_mod_cast (c i).den_pos.ne'
  rw [denom,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),clear,Rat.cast_def]
  push_cast
  field_simp
  ac_rfl

theorem clear_ne {c : Fin n → ℚ} {i : Fin n} (h : c i ≠ 0) : (clear c i : ℂ) ≠ 0 := by
  rw [clear_cast]
  exact mul_ne_zero (by exact_mod_cast (denom_pos c).ne') (by exact_mod_cast h)

end FiniteHilbert.TernaryCubic.Input
