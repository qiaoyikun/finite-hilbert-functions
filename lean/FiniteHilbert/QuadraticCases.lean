import FiniteHilbert.QuadraticRange

/-!
# The three possibilities for quadrics at and above the square
-/
open HilbertModality
namespace FiniteHilbert.Terminal.Quadrics

theorem at_square {n r q : ℕ} (hn : 0 < n) (hs : q+r = monomialCount n 2)
    (hp : n^2 ≤ r*q) :
    (n = 3 ∧ r = 3 ∧ q = 3) ∨
    (min r q = 2 ∧ 4 ≤ n) ∨ (3 ≤ min r q ∧ 4 ≤ n) := by
  rcases hp.eq_or_lt with he|he
  · have ht := twice n
    have hm : 2 ≤ min r q := by
      by_contra! hh
      rcases show r = 0 ∨ q = 0 ∨ r = 1 ∨ q = 1 by omega with h|h|h|h
      all_goals simp only [h,mul_one,one_mul,mul_zero,zero_mul] at he hs
      all_goals nlinarith
    by_cases h4 : 4 ≤ n
    · omega
    have hle : n^2 ≤ 9 := by nlinarith
    rcases show n = 1 ∨ n = 2 ∨ n = 3 by omega with hn'|hn'|hn'
    all_goals subst n
    · omega
    · omega
    rcases show r = 2 ∨ q = 2 ∨ r = 3 ∧ q = 3 by omega with hr|hq|hh
    · rw [hr] at he
      omega
    · rw [hq] at he
      omega
    exact .inl ⟨rfl,hh⟩
  rcases above_square hs he with h|h <;> omega

end FiniteHilbert.Terminal.Quadrics
