import FiniteHilbert.OperatorDescent

/-! Only the orders from the ceiling of half the size upwards are necessary. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {j r k : ℕ} {T : Op K n}

theorem descend {k : ℕ} (hj : 1 ≤ j)
    (h : ∀ m ≤ n, n ≤ 2*m → AtOrder T j r m) (hk : k ≤ n) : AtOrder T j r k := by
  by_cases hl : n ≤ 2*k
  · exact h k hk hl
  have he : 2*k < n := by omega
  exact (descend (k := k+1) hj h (show k+1 ≤ n by omega)).down he hj
termination_by n-k

theorem upper_half (T : Op K n) {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    (∀ k ≤ n, n ≤ 2*k → AtOrder T j r k) ↔ r ≤ finrank K (ker (T^j)) := by
  rw [← operator_iff]
  exact ⟨fun h _ hk ↦ descend hj h hk,fun h k hk _ ↦ h k hk⟩

end FiniteHilbert.PencilIndex
