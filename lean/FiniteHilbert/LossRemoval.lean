import FiniteHilbert.MirrorLoss

/-!
# Change of the reflection loss at a single pair of opposite weights
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

theorem loss_remove (S : Finset ℂ) (m r : ℂ → ℕ) (c p : ℂ)
    (he : ∀ x, x ≠ p → x ≠ 2*c-p → m x = r x) :
    loss S m c + 2*(m p*m (2*c-p)) ≤
      loss S r c + (m p)^2 + (m (2*c-p))^2 := by
  let q := 2*c-p
  have hi : 2*c-q = p := by unfold q; ring
  have hv : loss S m c ≤ loss S r c +
      (∑ x ∈ S, if x = p then m p - m q else 0) +
      (∑ x ∈ S, if x = q then m q - m p else 0) := by
    unfold loss
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x = p
    · rw [hx,if_pos rfl]
      exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    by_cases hy : x = q
    · rw [hy,if_pos rfl,hi]
      exact Nat.le_add_left _ _
    have hz : 2*c-x ≠ p := fun h ↦ hy (by unfold q; linear_combination -h)
    have hz' : 2*c-x ≠ q := fun h ↦ hx (by unfold q at h; linear_combination -h)
    rw [he x hx hy,he _ hz hz']
    omega
  rw [Finset.sum_ite_eq' S p (fun _ ↦ m p - m q),
      Finset.sum_ite_eq' S q (fun _ ↦ m q - m p)] at hv
  have ha : m p - m q + (m q - m p) + 2*(m p*m q) ≤ (m p)^2 + (m q)^2 := by
    have aux : ∀ x y : ℕ, x ≤ y → y - x + 2*(x*y) ≤ x^2 + y^2 := by
      intro x y h
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      nlinarith [show k ≤ k^2 by nlinarith]
    rcases le_total (m p) (m q) with h|h
    · rw [Nat.sub_eq_zero_of_le h,zero_add]
      exact aux _ _ h
    · rw [Nat.sub_eq_zero_of_le h,add_zero,mul_comm (m p),add_comm ((m p)^2)]
      exact aux _ _ h
  change loss S m c + 2*(m p*m q) ≤ loss S r c + (m p)^2 + (m q)^2
  split_ifs at hv <;> omega

end FiniteHilbert.Terminal.Quadrics
