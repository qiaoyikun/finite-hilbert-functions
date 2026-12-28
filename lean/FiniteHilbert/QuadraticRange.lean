import FiniteHilbert.QuadraticCost

/-!
# Where the product exceeds the square of the embedding dimension
-/
open HilbertModality
namespace FiniteHilbert.Terminal.Quadrics

theorem above_square {n r q : ℕ} (hs : q+r = monomialCount n 2)
    (hp : n^2 < r*q) :
    (min r q = 2 ∧ 5 ≤ n) ∨ (3 ≤ min r q ∧ 4 ≤ n) := by
  have he := twice n
  have hm : 2 ≤ min r q := by
    by_contra! hh
    rcases show r = 0 ∨ q = 0 ∨ r = 1 ∨ q = 1 by omega with h|h|h|h
    all_goals simp only [h,mul_one,one_mul,mul_zero,zero_mul] at hp hs
    all_goals nlinarith
  rcases hm.eq_or_lt with h2|h3
  · left
    refine ⟨h2.symm,?_⟩
    rcases show r = 2 ∨ q = 2 by omega with h|h <;> rw [h] at hp hs <;> omega
  right
  refine ⟨h3,?_⟩
  by_contra! hn
  have hle : n^2 ≤ 9 := by nlinarith
  have hr : r = 3 := by omega
  have hq : q = 3 := by omega
  rw [hr,hq] at hp
  omega

end FiniteHilbert.Terminal.Quadrics
