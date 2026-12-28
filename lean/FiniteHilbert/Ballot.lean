import FiniteHilbert.FlagFormulas
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Tactic.LinearCombination

/-!
# Ballot numbers for the binary diagrams

The coordinate i is the distance to the bottom of the current row.
One move to a later row increases this coordinate by one.
-/

namespace FiniteHilbert.Flags

def ballot : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m+1, i => ∑ b ∈ Finset.range (i+1), ballot m (b+1)

@[simp] theorem ballot_zero (i : ℕ) : ballot 0 i = 1 := rfl

theorem ballot_start (m : ℕ) : ballot (m+1) 0 = ballot m 1 := by
  rw [ballot]
  simp

theorem ballot_step (m i : ℕ) :
    ballot (m+1) (i+1) = ballot m (i+2) + ballot (m+1) i := by
  rw [ballot,Finset.sum_range_succ,ballot,add_comm]

@[simp] theorem ballot_one (i : ℕ) : ballot 1 i = i+1 := by
  rw [ballot]
  simp

/-- Ballot numbers as differences of adjacent binomial coefficients. -/
theorem ballot_formula (m i : ℕ) :
    ballot (m+1) i + (2*(m+1)+i).choose m = (2*(m+1)+i).choose (m+1) := by
  induction m generalizing i with
  | zero =>
    simp
    omega
  | succ m ih =>
    induction i with
    | zero =>
      rw [ballot_start,Nat.add_zero,show 2*(m+1+1) = (2*(m+1)+1)+1 by omega,
        Nat.choose_succ_succ (2*(m+1)+1) m,Nat.choose_succ_succ (2*(m+1)+1) (m+1)]
      have h : (2*(m+1)+1).choose (m+1+1) = (2*(m+1)+1).choose (m+1) :=
        Nat.choose_symm_of_eq_add (by omega)
      have := ih 1
      simp only [Nat.succ_eq_add_one] at *
      omega
    | succ i hi =>
      rw [ballot_step,← Nat.add_assoc,Nat.choose_succ_succ (2*(m+1+1)+i) m,
        Nat.choose_succ_succ (2*(m+1+1)+i) (m+1)]
      have := ih (i+2)
      rw [show 2*(m+1)+(i+2) = 2*(m+1+1)+i by omega] at this
      simp only [Nat.succ_eq_add_one] at *
      omega


/-- The top entry of a full triangle is the ordinary Catalan number. -/
theorem ballot_catalan (t : ℕ) : ballot t 1 = catalan (t+1) := by
  rw [← ballot_start]
  have h := ballot_formula t 0
  simp only [Nat.add_zero] at h
  have k := Nat.choose_succ_right_eq (2*(t+1)) t
  rw [show 2*(t+1)-t = t+2 by omega] at k
  apply Nat.eq_of_mul_eq_mul_left (show 0 < t+1+1 by omega)
  rw [succ_mul_catalan_eq_centralBinom,Nat.centralBinom]
  linear_combination (t+2)*h + k

theorem fastCatalan_eq (n : ℕ) : fastCatalan n = catalan n := by
  rw [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose_eq_descFactorial_div_factorial]
  rfl

end FiniteHilbert.Flags
