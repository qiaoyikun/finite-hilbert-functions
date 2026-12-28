import FiniteHilbert.LongScalarCriterion
import Mathlib.Algebra.GCDMonoid.Finset

/-! Clear all rows by one scalar. Input coefficients are in ascending order. -/
open HilbertModality hiding X
namespace FiniteHilbert.LongScalar

variable {d e n i : ℕ}


def divided (n : ℕ) (a : ℕ → ℚ) (i : ℕ) : ℚ := a i / n.choose i

def multiplier (n : ℕ) (a : ℕ → ℚ) : ℕ :=
  (Finset.range (n+1)).lcm fun i ↦ (divided n a i).den

def integralEntry (m : ℕ) (x : ℚ) : ℤ := (↑(m / x.den) : ℤ) * x.num

def integralRows (n : ℕ) (a : ℕ → ℚ) (i : ℕ) : ℤ :=
  integralEntry (multiplier n a) (divided n a i)

theorem multiplier_ne (n : ℕ) (a : ℕ → ℚ) : multiplier n a ≠ 0 := by
  rw [multiplier,Ne,Finset.lcm_eq_zero_iff]
  exact fun ⟨_,_,h⟩ ↦ Rat.den_ne_zero _ h

theorem integralRows_cast (a : ℕ → ℚ) (hi : i ≤ n) :
    (integralRows n a i : ℂ) = multiplier n a * (divided n a i : ℂ) := by
  have h : (divided n a i).den ∣ multiplier n a :=
    Finset.dvd_lcm (f := fun j ↦ (divided n a j).den)
      (Finset.mem_range.mpr (by omega))
  rw [integralRows,integralEntry,Int.cast_mul,Int.cast_natCast,Nat.cast_div_charZero h,
    Rat.cast_def]
  ring

open Polynomial ScalarTail

theorem point_scale (hd : 2 ≤ d) (hl : d < e) {s t : Coeff} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ i, i ≤ d-2 → t i = c * s i) :
    point hd hl.le s = point hd hl.le t := by
  have hp : encode (d-2) t = C c * encode (d-2) s := by
    ext i
    rw [coeff_C_mul,encode_coeff,encode_coeff]
    by_cases hi : i ≤ d-2
    · rw [h i hi,mul_left_comm]
    simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]
  apply point_eq_of_affine hd hl
  exact ⟨0,1,c,one_ne_zero,hc,fun z ↦ by simp [hp]⟩

end FiniteHilbert.LongScalar
