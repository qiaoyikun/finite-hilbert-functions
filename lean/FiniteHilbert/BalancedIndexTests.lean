import FiniteHilbert.SingularIndexFormula

/-! Detect both ends of a balanced list using two adjacent defect tests. -/
noncomputable section
namespace FiniteHilbert.Segre.Kronecker

variable {L M : List ℕ} {j k r : ℕ}

def BalancedAt (L : List ℕ) (k : ℕ) : Prop := ∀ i ∈ L, k ≤ i ∧ i ≤ k+1

theorem excess_zero_iff : excess L j = 0 ↔ ∀ i ∈ L, j ≤ i := by
  induction L with
  | nil => simp [excess]
  | cons a L ih =>
    rw [excess_cons,Nat.add_eq_zero,Nat.sub_eq_zero_iff_le,ih,List.forall_mem_cons]

theorem excess_lower (L : List ℕ) (j : ℕ) : j * L.length ≤ excess L j + L.sum := by
  induction L with
  | nil => simp [excess]
  | cons a L ih =>
    rw [excess_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem excess_eq_iff : excess L j + L.sum = j * L.length ↔ ∀ i ∈ L, i ≤ j := by
  induction L with
  | nil => simp [excess]
  | cons a L ih =>
    have := excess_lower L j
    rw [excess_cons,List.sum_cons,List.length_cons,Nat.mul_succ,List.forall_mem_cons,← ih]
    omega

theorem balanced_iff : BalancedAt L k ↔
    excess L k = 0 ∧ excess L (k+1) + L.sum = (k+1)*L.length := by
  rw [excess_zero_iff,excess_eq_iff]
  simp only [BalancedAt,forall_and]

end FiniteHilbert.Segre.Kronecker
