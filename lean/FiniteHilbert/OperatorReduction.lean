import FiniteHilbert.OperatorRelations

/-! Every vector polynomial has its constant evaluation as representative. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

theorem reduces_mul (T : Op K n) (j : ℕ) (p : K[X]) (x : Fin n → K) :
    p • liftVec x - liftVec (aeval T p x) ∈ lattice T j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_smul,map_add,LinearMap.add_apply,map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hp hq
  | monomial a c =>
    rw [← C_mul_X_pow_eq_monomial,mul_comm,mul_smul,map_mul,map_pow,aeval_X,
      aeval_C,Module.End.mul_apply,Module.algebraMap_end_apply,Polynomial.C_eq_algebraMap,
      algebraMap_smul,← map_smul]
    exact reduces T j a (c • x)

theorem reduction (T : Op K n) (j : ℕ) (u : Col K n) :
    u - liftVec (evaluate T u) ∈ lattice T j := by
  have he : (∑ i, u i • liftVec (Pi.single i (1 : K) : Fin n → K)) = u := by
    funext t
    simp [Finset.sum_apply,lift_apply,Pi.single_apply]
  rw [eval_apply,map_sum]
  nth_rw 1 [← he]
  rw [← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ ↦ reduces_mul T j _ _

theorem mem_iff (T : Op K n) (j : ℕ) (u : Col K n) :
    u ∈ lattice T j ↔ evaluate T u ∈ range (T^j) := by
  refine ⟨eval_lattice T j,?_⟩
  rintro ⟨x,hx⟩
  have h := reduces T j j x
  rw [hx] at h
  have hv := (lattice T j).sub_mem (contains_power T j (liftVec x)) h
  rw [sub_sub_cancel] at hv
  exact (Submodule.sub_mem_iff_left _ hv).mp (reduction T j u)

end FiniteHilbert.PencilIndex
