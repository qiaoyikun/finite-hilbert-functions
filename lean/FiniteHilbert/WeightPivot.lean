import Mathlib.Data.Int.GCD
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-! Extended Euclidean algorithm for a list of coefficients with positive integer weights. -/
namespace FiniteHilbert.Weights

variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [DecidableEq L] {r i : ℕ} {c f : ℕ → K}


/-- The first projection is the gcd of active weights.
The second is a nonzero element of that weight. -/
def pivot (c : ℕ → K) : ℕ → ℕ × K
  | 0 => (0, 1)
  | j+1 =>
    let (g,b) := pivot c j
    if c (j+1) = 0 then (g,b)
    else (g.gcd (j+1), b ^ g.gcdA (j+1) * c (j+1) ^ g.gcdB (j+1))

theorem pivot_ne (c : ℕ → K) (r : ℕ) : (pivot c r).2 ≠ 0 := by
  induction r with
  | zero => exact one_ne_zero
  | succ r ih =>
    by_cases h : c (r+1) = 0
    · simpa [pivot,h] using ih
    simp only [pivot,if_neg h]
    exact mul_ne_zero (zpow_ne_zero _ ih) (zpow_ne_zero _ h)

theorem pivot_dvd (hi : i ≤ r) (hc : c i ≠ 0) :
    (pivot c r).1 ∣ i := by
  induction r with
  | zero => exact (Nat.eq_zero_of_le_zero hi).symm ▸ Nat.dvd_zero _
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hi with e|e
    · subst i
      simp only [pivot,if_neg hc]
      exact Nat.gcd_dvd_right _ _
    have h := ih (by omega)
    by_cases he : c (r+1) = 0
    · simpa [pivot,he] using h
    simp only [pivot,if_neg he]
    exact (Nat.gcd_dvd_left _ _).trans h


omit [DecidableEq K] in
theorem bezout_power {w : K} (hw : w ≠ 0) (a b : ℕ) :
    (w ^ a) ^ a.gcdA b * (w ^ b) ^ a.gcdB b = w ^ a.gcd b := by
  rw [← zpow_natCast,← zpow_natCast w b,← zpow_natCast w (a.gcd b),Nat.gcd_eq_gcd_ab,
    zpow_add₀ hw,zpow_mul,zpow_mul]

theorem pivot_scale {w : K} (hw : w ≠ 0) (h : ∀ i, i ≤ r → f i = w^i * c i) :
    pivot f r = ((pivot c r).1,w^(pivot c r).1 * (pivot c r).2) := by
  induction r with
  | zero => simp [pivot]
  | succ r ih =>
    have hr := ih fun i hi ↦ h i (by omega)
    simp only [pivot,hr,h (r+1) le_rfl]
    by_cases hc : c (r+1) = 0
    · simp only [hc,mul_zero,if_true]
    have hf := mul_ne_zero (pow_ne_zero (r+1) hw) hc
    simp only [if_neg hc,if_neg hf, mul_zpow]
    rw [mul_mul_mul_comm,bezout_power hw]

end FiniteHilbert.Weights
