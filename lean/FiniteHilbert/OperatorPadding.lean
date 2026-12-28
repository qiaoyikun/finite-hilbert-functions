import FiniteHilbert.OperatorMinors
import FiniteHilbert.MinorKernelVector

/-! One added vector and covector multiply any selected minor by X. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {k : ℕ} {T : Op K n}

theorem extend_row (u : Fin n → K) (hu : T u = 0) (a : Dual K (Fin n → K)) :
    extend a (relation T u) = X * C (a u) := by
  simp [relation,hu,extend_lift]

theorem pad (h : k < finrank K (ker T)) (v : Fin k → Fin n → K)
    (l : Fin k → Dual K (Fin n → K)) :
    ∃ (w : Fin (k+1) → Fin n → K) (b : Fin (k+1) → Dual K (Fin n → K)),
      operatorMinor T w b = X * operatorMinor T v l := by
  obtain ⟨u,a,hu,ha,hl⟩ := extra_vector h l
  refine ⟨Fin.cons u v,Fin.cons a l,?_⟩
  unfold operatorMinor
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [extend_row u hu,ha,hl,Matrix.submatrix]

end FiniteHilbert.PencilIndex
