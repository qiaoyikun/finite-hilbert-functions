import FiniteHilbert.DiagonalSamples

/-!
# The diagonal hyperplane and the tests at omitted coordinates
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (hd : 2 ≤ lastDegree H)
variable {n : ℕ}


def total (n : ℕ) : Vec n →ₗ[ℂ] ℂ := ∑ i, LinearMap.proj i

theorem total_apply (x : Vec n) : total n x = ∑ i, x i := by
  simp only [total,LinearMap.sum_apply,LinearMap.proj_apply]

theorem total_kernel (hn : 0 < n) : finrank ℂ (LinearMap.ker (total n)) = n - 1 := by
  let i : Fin n := ⟨0,hn⟩
  have ht : Function.Surjective (total n) :=
    fun a ↦ ⟨a • basisVector i,by rw [map_smul,total_apply,axis_sum,smul_eq_mul,mul_one]⟩
  have h := (total n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ht,finrank_top,Module.finrank_self,finrank_pi,
    Fintype.card_fin] at h
  omega

def diagonalPlane (H : HF) :=
  (LinearMap.ker (total (embDim H))).map (diagonal H)

include hd in
theorem diagonal_rank (hn : 0 < embDim H) :
    finrank ℂ (diagonalPlane H) = embDim H - 1 := by
  rw [diagonalPlane,← (Submodule.equivMapOfInjective _ (diagonal_injective hd) _).finrank_eq,
    total_kernel hn]

theorem difference_mem (i j : Fin (embDim H)) :
    diagonal H (basisVector i - basisVector j) ∈ diagonalPlane H :=
  ⟨_,by
    change total _ (basisVector i - basisVector j) = 0
    rw [map_sub,total_apply,total_apply,axis_sum,axis_sum,sub_self],rfl⟩

def omission (H : HF) : W H →ₗ[ℂ] (ℂ × Vec (embDim H)) :=
  (∑ i, sample (H := H) (basisVector i)).prod
    (LinearMap.pi fun k ↦ sample (1 - basisVector k) + sample (basisVector k))

include hd in
theorem omit_diagonal (c : Vec (embDim H)) (k : Fin (embDim H)) :
    sample (1 - basisVector k) (diagonal H c) + sample (basisVector k) (diagonal H c) =
      total _ c := by
  rw [sample_diagonal,sample_diagonal,total_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = k <;> simp [axis_delta,hi,zero_pow (by omega : lastDegree H ≠ 0)]

include hd in
theorem omission_kernel : diagonalPlane H ≤ LinearMap.ker (omission H) := by
  rintro _ ⟨c,hc,rfl⟩
  change total _ c = 0 at hc
  rw [LinearMap.mem_ker]
  apply Prod.ext
  · change (∑ i, sample (H := H) (basisVector i)) (diagonal H c) = 0
    simpa only [LinearMap.sum_apply,axis_diagonal hd,total_apply] using hc
  funext k
  exact (omit_diagonal hd c k).trans hc

end FiniteHilbert.Terminal
