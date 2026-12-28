import FiniteHilbert.OperatorDegree

/-! Operator minors on a fixed frame of rows. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

abbrev Cov (K : Type*) [Field K] (n : ℕ) := Dual K (Fin n → K)

def DualFrame (v : Fin k → Fin n → K) (d : Fin k → Cov K n) : Prop :=
  ∀ i b, d b (v i) = if i = b then 1 else 0

def rowSpace (T : Op K n) (v : Fin k → Fin n → K) : Submodule K K[X] :=
  Submodule.span K (Set.range (operatorMinor T v))

theorem row_mem (T : Op K n) (v : Fin k → Fin n → K) (l : Fin k → Cov K n) :
    operatorMinor T v l ∈ rowSpace T v := Submodule.subset_span ⟨l,rfl⟩

variable {v : Fin k → Fin n → K} {d : Fin k → Cov K n}

theorem DualFrame.top (h : DualFrame v d) (T : Op K n) :
    (operatorMinor T v d).coeff k = 1 := by
  have he : leadingMatrix v d = 1 := by ext i b; simp [leadingMatrix,h i b,Matrix.one_apply]
  rw [operator_coeff,he,Matrix.det_one]

theorem DualFrame.degree (h : DualFrame v d) (T : Op K n) :
    (operatorMinor T v d).natDegree = k :=
  le_antisymm (operator_degree ..) (le_natDegree_of_ne_zero (by rw [h.top]; exact one_ne_zero))

theorem row_degree {q : K[X]} (hq : q ∈ rowSpace T v) : q.natDegree ≤ k := by
  induction hq using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l,rfl⟩ := hp
    exact operator_degree ..
  | zero => simp
  | add x y _ _ hx hy => exact (natDegree_add_le _ _).trans (max_le hx hy)
  | smul c x _ hx => exact (natDegree_smul_le _ _).trans hx

end FiniteHilbert.PencilIndex
