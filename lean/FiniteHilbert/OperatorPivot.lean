import FiniteHilbert.InvariantRows

/-! Eliminate the constant entries of a selected column off its pivot. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

variable {v : Fin k → Fin n → K} {d : Fin k → Cov K n}

def pivotRows (v : Fin k → Fin n → K) (i : Fin k) (c : Fin k → K) :=
  fun j ↦ v j + c j • v i

theorem pivot_minor (T : Op K n) (i : Fin k) (c : Fin k → K) (hc : c i = 0)
    (v : Fin k → Fin n → K) (l : Fin k → Cov K n) :
    operatorMinor T (pivotRows v i c) l = operatorMinor T v l := by
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j ↦ C (c j)) i (by simp [hc])
  intro j b
  simp [pivotRows,relation,extend_lift]
  ring

theorem choose_pivot (h : ¬ StableRows T v) :
    ∃ (i : Fin k) (a : Cov K n) (c : Fin k → K), c i = 0 ∧
      (∀ j, a (pivotRows v i c j) = 0) ∧
      ∀ j, a (T (pivotRows v i c j)) = if j = i then -1 else 0 := by
  unfold StableRows at h
  push_neg at h
  obtain ⟨a,ha,i,hi⟩ := h
  let b := -(a (T (v i)))⁻¹ • a
  have hb : b (T (v i)) = -1 := by simp [b,hi]
  let c := fun j ↦ if j = i then 0 else b (T (v j))
  refine ⟨i,b,c,by simp [c],?_,?_⟩
  · intro j; simp [pivotRows,b,ha]
  intro j
  by_cases hj : j = i
  · subst j; simp [pivotRows,c,hb]
  simp [pivotRows,c,hj,hb]

end FiniteHilbert.PencilIndex
