import FiniteHilbert.SplitOrder
import FiniteHilbert.SplitProfiles

/-! The two records have a single altered order, with a unit increase. -/
noncomputable section
open FiniteHilbert.PencilIndex
namespace FiniteHilbert.Segre.MinorSharp

variable {n k r s : ℕ} {f g : ℕ → ℕ}

theorem split_signature (t : ℂ)
    (hf : MinimumPair n f (profile (left r s) t))
    (hg : MinimumPair n g (profile (right r s) t))
    (hk : k ≤ n) (he : t ≠ 0 ∨ n-k ≠ r+1) : f k = g k := by
  by_cases ht : t = 0
  · subst t
    exact hf.split_eq hg (by simp [left_zero]) (by simp [left_zero]) (right_one r s)
      (agree_later r s) hk (he.resolve_left (by simp))
  exact hf.agree hg hk (agree_away r s t ht)

theorem split_increase (hf : MinimumPair n f (profile (left r s) 0))
    (hg : MinimumPair n g (profile (right r s) 0)) (hk : k ≤ n) (he : n-k = r+1) :
    f k = 0 ∧ g k = 1 := by
  refine hf.split_at hg (fun j ↦ ?_) (right_one r s) (agree_later r s) hk he
  rw [left_zero]
  exact Nat.mul_le_mul_right _ (min_le_left _ _)

end FiniteHilbert.Segre.MinorSharp
