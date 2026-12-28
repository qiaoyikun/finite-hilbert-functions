import FiniteHilbert.QuadraticProduct
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Symmetry and uniqueness for the quadratic count

At distance at most two from either end, the coefficient is one. Every coefficient at distance at least three from the ends
is at least two. The executable count only computes the shorter tail.
-/

namespace FiniteHilbert.Monomial.Quadratic

variable {n r s : ℕ}

def total (n : ℕ) := (n+1)*n/2

theorem total_eq (n : ℕ) : total n = (n+1).choose 2 := by
  rw [total,Nat.choose_two_right,Nat.add_sub_cancel]

theorem total_zero : total 0 = 0 := rfl

theorem total_succ (n : ℕ) : total (n+1) = total n + (n+1) := by
  rw [total_eq,total_eq,Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right,add_comm]

theorem le_total (n : ℕ) : n ≤ total n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [total_succ]; omega

theorem total_lower (hn : 3 ≤ n) : n+3 ≤ total n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [total_succ]; omega

theorem count_zero (r : ℕ) : count 0 r = if r = 0 then 1 else 0 := by
  rw [count_correct,count_shapes,series_zero,Polynomial.coeff_one]

theorem count_succ (n r : ℕ) :
    count (n+1) r = count n r + if n+1 ≤ r then count n (r-(n+1)) else 0 := by
  simp only [count_correct,count_shapes,series_succ,mul_add,mul_one,
    Polynomial.coeff_add,Polynomial.coeff_mul_X_pow']

theorem count_vanish (h : total n < r) : count n r = 0 := by
  induction n generalizing r with
  | zero => rw [count_zero,if_neg (by omega)]
  | succ n ih =>
    rw [total_succ] at h
    rw [count_succ,ih (by omega),if_pos (by omega),ih (by omega),zero_add]

theorem count_pos (h : r ≤ total n) : 0 < count n r := by
  induction n generalizing r with
  | zero => rw [total_zero] at h; rw [count_zero,if_pos (by omega)]; exact Nat.zero_lt_one
  | succ n ih =>
    rw [count_succ]
    by_cases hr : r ≤ total n
    · exact Nat.add_pos_left (ih hr) _
    rw [total_succ] at h
    have := le_total n
    rw [if_pos (by omega)]
    exact Nat.add_pos_right _ (ih (by omega))

theorem count_symm (h : r+s = total n) : count n r = count n s := by
  induction n generalizing r s with
  | zero =>
    rw [total_zero] at h
    rw [show r = s by omega]
  | succ n ih =>
    have aux (i j : ℕ) (he : i+j = total (n+1)) :
        count n i = if n+1 ≤ j then count n (j-(n+1)) else 0 := by
      rw [total_succ] at he
      split
      · exact ih (by omega)
      exact count_vanish (by omega)
    rw [count_succ,count_succ,← aux r s h,← aux s r ((add_comm _ _).trans h),add_comm]

theorem stabilize (h : r ≤ n) : count n r = count r r := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n h ih => rw [count_succ,if_neg (by omega),add_zero,ih]

theorem first_three (h : r ≤ total n) (hr : r ≤ 2) : count n r = 1 := by
  have hn : r ≤ n := by
    by_cases hn : 2 ≤ n
    · omega
    interval_cases n <;> simp [total] at h <;> omega
  rw [stabilize hn]
  interval_cases r <;> decide

theorem middle (hr : 3 ≤ r) (hs : r + 3 ≤ total n) : 2 ≤ count n r := by
  induction n generalizing r with
  | zero => rw [total_zero] at hs; omega
  | succ n ih =>
    rw [total_succ] at hs
    rw [count_succ]
    by_cases hl : n+1 ≤ r
    · rw [if_pos hl]
      by_cases hh : r ≤ total n
      · have := count_pos hh
        have := count_pos (n := n) (r := r-(n+1)) (by omega)
        omega
      have hn : 3 ≤ n := by
        by_contra! hn
        interval_cases n <;> norm_num [total] at hs hh <;> omega
      have := total_lower hn
      exact le_add_left (ih (r := r-(n+1)) (by omega) (by omega))
    have := total_lower (n := n) (by omega)
    exact le_add_right (ih hr (by omega))

theorem count_one_iff (h : r ≤ total n) :
    count n r = 1 ↔ min r (total n - r) ≤ 2 := by
  constructor
  · intro hc
    by_contra! hh
    have := middle (n := n) (r := r) (by omega) (by omega)
    omega
  intro hr
  by_cases h' : r ≤ 2
  · exact first_three h h'
  rw [count_symm (s := total n - r) (by omega)]
  exact first_three (Nat.sub_le _ _) (by omega)

def fast (n r : ℕ) : ℕ :=
  if total n < r then 0
  else
    let k := min r (total n-r)
    if k ≤ 2 then 1 else count (min n k) k

theorem fast_correct (n r : ℕ) : fast n r = count n r := by
  unfold fast
  split
  · exact (count_vanish (by assumption)).symm
  rename_i h
  dsimp only
  split
  · exact ((count_one_iff (le_of_not_gt h)).mpr (by assumption)).symm
  let k := min r (total n-r)
  have he : count (min n k) k = count n k := by
    rcases Nat.le_total n k with hl|hl
    · rw [min_eq_left hl]
    rw [min_eq_right hl,stabilize hl]
  rw [he]
  rcases Nat.le_total r (total n-r) with hl|hl
  · rw [show k = r from min_eq_left hl]
  exact count_symm (by dsimp [k]; omega)

end FiniteHilbert.Monomial.Quadratic
