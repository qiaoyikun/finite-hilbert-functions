import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! For integer m the cubic Y³ + m(Y−1)² has rational roots only at two values of m. -/
noncomputable section
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {m : ℤ} {y : ℚ}

theorem integral_root (h : y^3 + (m : ℚ)*(y-1)^2 = 0) : ∃ z : ℤ, (z : ℚ) = y := by
  have hy : (y-1).den ∣ y.den := by
    rw [sub_eq_add_neg]
    simpa using Rat.add_den_dvd y (-1)
  have hd : y.den^3 ∣ y.den^2 := by
    have he : y^3 = ((-m : ℤ) : ℚ)*(y-1)^2 := by push_cast; linarith
    rw [← Rat.den_pow,he]
    refine dvd_trans (Rat.mul_den_dvd _ _) ?_
    rw [Rat.den_intCast,one_mul,Rat.den_pow]
    exact pow_dvd_pow_of_dvd hy 2
  refine ⟨y.num,(Rat.den_eq_one_iff y).mp ?_⟩
  have hp := y.den_pos
  have hh := Nat.le_of_dvd (pow_pos hp 2) hd
  by_contra he
  have := (Nat.pow_le_pow_iff_right (by omega : 1 < y.den)).mp hh
  omega

theorem integer_cases {z : ℤ} (h : z^3 + m*(z-1)^2 = 0) :
    z = 0 ∧ m = 0 ∨ z = 2 ∧ m = -8 := by
  have hd : z-1 ∣ (1 : ℤ) := by
    use -(z^2+z+1+m*(z-1))
    linear_combination h
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with e|e
  · have hz : z = 2 := by omega
    rw [hz] at h
    exact .inr ⟨hz,by linarith⟩
  have hz : z = 0 := by omega
  rw [hz] at h
  exact .inl ⟨hz,by linarith⟩

theorem rational_cases (h : y^3 + (m : ℚ)*(y-1)^2 = 0) :
    m = 0 ∨ m = -8 := by
  obtain ⟨z,rfl⟩ := integral_root h
  have he : z^3 + m*(z-1)^2 = 0 := by exact_mod_cast h
  exact (integer_cases he).imp And.right And.right

end FiniteHilbert.Segre.Four.Chart
