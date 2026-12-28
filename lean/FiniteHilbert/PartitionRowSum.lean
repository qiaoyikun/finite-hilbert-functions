import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Row sums with implicit zero padding for integer partitions. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

variable {l k : List ℕ} {a b : ℕ}

def addRows : List ℕ → List ℕ → List ℕ
  | [],k => k
  | l,[] => l
  | a::l,b::k => (a+b)::addRows l k

theorem addRows_sum (l k : List ℕ) : (addRows l k).sum = l.sum + k.sum := by
  induction l generalizing k with
  | nil => simp [addRows]
  | cons a l ih =>
    cases k with
    | nil => simp [addRows]
    | cons b k => simp [addRows,ih]; omega

theorem addRows_drop (l k : List ℕ) (c : ℕ) :
    (addRows l k).drop c = addRows (l.drop c) (k.drop c) := by
  have hr (z : List ℕ) : addRows z [] = z := by cases z <;> rfl
  induction c generalizing l k with
  | zero => simp
  | succ c ih =>
    cases l with
    | nil => simp [addRows]
    | cons a l =>
      cases k with
      | nil => simp [hr]
      | cons b k => exact ih l k

theorem addRows_pos (hl : ∀ i ∈ l, 0 < i) (hk : ∀ j ∈ k, 0 < j) :
    ∀ z ∈ addRows l k, 0 < z := by
  induction l generalizing k with
  | nil => simpa only [addRows] using hk
  | cons a l ih =>
    cases k with
    | nil => exact hl
    | cons b k =>
      simp only [List.forall_mem_cons,addRows] at hl hk ⊢
      exact ⟨Nat.add_pos_left hl.1 _,ih hl.2 hk.2⟩

theorem addRows_le (hl : ∀ i ∈ l, i ≤ a) (hk : ∀ j ∈ k, j ≤ b) :
    ∀ z ∈ addRows l k, z ≤ a + b := by
  induction l generalizing k with
  | nil =>
    rw [addRows]
    exact fun z hz ↦ (hk _ hz).trans (Nat.le_add_left ..)
  | cons i l ih =>
    cases k with
    | nil => exact fun z hz ↦ (hl _ hz).trans (Nat.le_add_right ..)
    | cons j k =>
      simp only [List.forall_mem_cons,addRows] at hl hk ⊢
      exact ⟨Nat.add_le_add hl.1 hk.1,ih hl.2 hk.2⟩

theorem addRows_sorted (hl : l.Sorted (· ≥ ·)) (hk : k.Sorted (· ≥ ·)) :
    (addRows l k).Sorted (· ≥ ·) := by
  induction l generalizing k with
  | nil => simpa only [addRows] using hk
  | cons a l ih =>
    cases k with
    | nil => exact hl
    | cons b k =>
      rw [List.sorted_cons] at hl hk
      exact List.sorted_cons.mpr ⟨addRows_le hl.1 hk.1,ih hl.2 hk.2⟩

end FiniteHilbert.Segre.Collision
