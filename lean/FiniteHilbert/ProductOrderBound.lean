import Mathlib.Algebra.Polynomial.RingDivision

/-! An upper bound on the order of a product from two failures of divisibility. -/
open Polynomial
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K]

theorem product_order {p q : K[X]} {a b r : ℕ}
    (hp : ¬ X^(a+1) ∣ p) (hq : ¬ X^(b+1) ∣ q) (hr : X^r ∣ p*q) :
    r ≤ a+b := by
  have hpn : p ≠ 0 := fun e ↦ hp (e.symm ▸ dvd_zero _)
  have hqn : q ≠ 0 := fun e ↦ hq (e.symm ▸ dvd_zero _)
  have hm := mul_ne_zero hpn hqn
  have hr' : r ≤ rootMultiplicity 0 (p*q) := by
    simpa [le_rootMultiplicity_iff hm] using hr
  rw [rootMultiplicity_mul hm] at hr'
  apply hr'.trans
  apply Nat.add_le_add
  · apply Nat.le_of_not_gt
    intro h
    exact hp (by simpa using (le_rootMultiplicity_iff hpn).mp (Nat.succ_le_of_lt h))
  apply Nat.le_of_not_gt
  intro h
  exact hq (by simpa using (le_rootMultiplicity_iff hqn).mp (Nat.succ_le_of_lt h))

end FiniteHilbert.PencilIndex
