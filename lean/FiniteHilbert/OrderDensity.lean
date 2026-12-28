import FiniteHilbert.OrderAmbiguity
import FiniteHilbert.LengthGrowth

/-!
# Density of finite-type functions recoverable from the three integers

The recovered count differs from 5l/4 by a bounded amount even
though the total finite count still contains the Pascal-pair term.
-/

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Inverse

theorem bounded_loss {l : ℕ} (hl : 17 ≤ l) :
    Length.num l - (recoverable l).card ≤ 2 * Nat.log 2 l + 10 := by
  rw [unrecoverable_formula hl]
  have := (ambiguous_bounds hl).2
  have := ordered_log l
  omega

theorem recovery_bounds {l : ℕ} (hl : 17 ≤ l) :
    5*l ≤ 4*(recoverable l).card + 21 ∧ 4*(recoverable l).card + 4 ≤ 5*l := by
  have h := recovery_partition l
  rw [ambiguous_formula hl,OrderShape.count_formula _ (by omega)] at h
  have := Q_le l
  split_ifs at h <;> omega

theorem bounds_sharp :
    5*65 = 4*(recoverable 65).card + 21 ∧ 4*(recoverable 28).card + 4 = 5*28 := by
  rw [← recoverableCount_eq,← recoverableCount_eq]
  decide

open Asymptotics Filter Topology

theorem recovery_error :
    (fun l ↦ ((recoverable l).card : ℝ) - 5/4 * l) =O[atTop] (fun _ ↦ (1:ℝ)) := by
  apply IsBigO.of_bound 6
  filter_upwards [eventually_ge_atTop 17] with l hl
  obtain ⟨ha,hb⟩ := recovery_bounds hl
  have h₁ : 5*(l : ℝ) ≤ 4*(recoverable l).card + 21 := by exact_mod_cast ha
  have h₂ : 4*((recoverable l).card : ℝ) + 4 ≤ 5*l := by exact_mod_cast hb
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem recovery_limit :
    Tendsto (fun l ↦ ((recoverable l).card : ℝ) / l) atTop (𝓝 (5/4)) :=
  slope _ _ (recovery_error.trans one_log)

/-- Asymptotically almost every finite-type function is determined by
its length, vertex count and cover count. -/
theorem recovery_density :
    Tendsto (fun l ↦ ((recoverable l).card : ℝ) / Length.num l) atTop (𝓝 1) := by
  have h := recovery_limit.div Length.num_limit (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with l hl
  have he : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ he]

end FiniteHilbert.Inverse
