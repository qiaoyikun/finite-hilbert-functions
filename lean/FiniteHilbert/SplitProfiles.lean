import FiniteHilbert.SplitBlockLists

/-! The two records differ only at zero and the first power. -/
noncomputable section
namespace FiniteHilbert.Segre.MinorSharp

variable {n k r s : ℕ}

theorem left_zero (r s j : ℕ) :
    profile (left r s) 0 j = min j 2 * (r+1) := by
  cases j with
  | zero => simp
  | succ j => simp [left,doubles_profile,profile_ones]

theorem right_one (r s : ℕ) : profile (right r s) 0 1 = (r+1)+1 := by
  simp [right,doubles_profile,profile_ones,Nat.add_assoc]

theorem agree_later (r s j : ℕ) (hj : j ≠ 1) :
    profile (left r s) 0 j = profile (right r s) 0 j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [left_zero]
    simp [right,profile_ones,doubles_profile,min_eq_right (show 2 ≤ j+1 by omega)]
    omega

theorem agree_away (r s : ℕ) (t : ℂ) (ht : t ≠ 0) (j : ℕ) :
    profile (left r s) t j = profile (right r s) t j := by
  cases j with
  | zero => simp
  | succ j => simp [left,right,profile_ones,doubles_profile,Ne.symm ht]

end FiniteHilbert.Segre.MinorSharp
