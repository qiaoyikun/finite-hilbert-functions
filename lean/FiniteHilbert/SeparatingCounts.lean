import Mathlib.Order.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.SplitIfs

/-! Two order indicators localize any strict subcomparison. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {α : Type*} [PartialOrder α] {P Q S T : α}

def past (P R : α) : ℕ := if R ≤ P then 0 else 1
def reached (P R : α) : ℕ := if P ≤ R then 1 else 0

theorem past_mono (P : α) : Monotone (past P) := by
  intro S T h
  unfold past
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · decide
  · exact False.elim (h₁ (h.trans h₂))
  · exact le_rfl

theorem reached_mono (P : α) : Monotone (reached P) := by
  intro S T h
  unfold reached
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact False.elim (h₂ (h₁.trans h))
  · decide
  · exact le_rfl

theorem separated_interval (h : S < T)
    (hs : ∀ F : α → ℕ, Monotone F → F S < F T → F P < F Q) :
    P ≤ S ∧ T ≤ Q := by
  have h₁ := hs (past S) (past_mono _) (by simp [past,h.not_ge])
  have h₂ := hs (reached T) (reached_mono _) (by simp [reached,h.not_ge])
  unfold past at h₁
  unfold reached at h₂
  constructor
  · by_contra hn
    rw [if_neg hn] at h₁
    split at h₁ <;> omega
  by_contra hn
  rw [if_neg hn] at h₂
  exact (Nat.not_lt_zero _) h₂

end FiniteHilbert.Segre.Collision
