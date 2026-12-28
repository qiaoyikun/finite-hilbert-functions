import FiniteHilbert.InverseMinimum
import FiniteHilbert.ExactMinorOrder

/-! A formula for each common exponent in terms of powers of the operator. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

variable [Infinite K]

theorem operator_pair (T : Op K n) {f : ℕ → ℕ} (h : ∀ i ≤ n, ExactOrder T i (f i)) :
    MinimumPair n f (fun j ↦ finrank K (ker (T^j))) where
  convex i hi := (h i (by omega)).convex (h (i+1) (by omega)) (h (i+2) hi)
  bound i hi := (h i hi).bound hi
  minimum j r := by
    rw [← operator_iff]
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ (h i hi).weighted _ _

theorem maximum_order (T : Op K n) (hk : k ≤ n) :
    ExactOrder T k ((Finset.range (n+1)).sup
      (fun j ↦ finrank K (ker (T^j)) - j*(n-k))) := by
  classical
  have hf : ∀ i, ∃ a, i ≤ n → ExactOrder T i a := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨a,ha⟩ := exact_exists T hi
      exact ⟨a,fun _ ↦ ha⟩
    exact ⟨0,fun h ↦ False.elim (hi h)⟩
  choose f he using hf
  rw [← (operator_pair T he).inverse hk]
  exact he k hk

end FiniteHilbert.PencilIndex
