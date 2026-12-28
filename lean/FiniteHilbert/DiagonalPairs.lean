import FiniteHilbert.DiagonalSamples

/-!
# Two-coordinate evaluations isolate the mixed terms of a variation
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (hd : 2 ≤ lastDegree H)
variable {n : ℕ}
variable (t : ℂ) {i j : Fin (embDim H)} (hij : i ≠ j)
  (c : Vec (embDim H)) (T : Fin (embDim H) → Vec (embDim H))


def cross (H : HF) (t : ℂ) (i j : Fin (embDim H)) : Dual ℂ (W H) :=
  sample (basisVector i + t • basisVector j) -
    sample (basisVector i) - t ^ lastDegree H • sample (basisVector j)

include hij

theorem pair_sum (g : Fin (embDim H) → ℂ) (hg : ∀ k, k ≠ i → k ≠ j → g k = 0) :
    ∑ k, g k = g i + g j := by
  rw [← Finset.sum_pair (f := g) hij]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact hg k hk.1 hk.2

include hd in
theorem cross_diagonal : cross H t i j (diagonal H c) = 0 := by
  simp only [cross,LinearMap.sub_apply,LinearMap.smul_apply,axis_diagonal hd,smul_eq_mul]
  rw [sample_diagonal,pair_sum hij]
  · simp [axis_delta,hij,hij.symm]
    ring
  intro k hki hkj
  simp [axis_delta,hki,hkj,zero_pow (by omega : lastDegree H ≠ 0)]

theorem cross_variation :
    cross H t i j (variation hd c T) =
      c i * t * T i j + c j * t ^ (lastDegree H - 1) * T j i := by
  simp only [cross,LinearMap.sub_apply,LinearMap.smul_apply,axis_variation,smul_eq_mul]
  rw [sample_variation,pair_sum hij]
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis_delta,ite_true,if_neg hij,
      if_neg hij.symm,zero_add,add_zero,mul_one,mul_zero,one_pow,map_add,map_smul,
      SymSq.dual_symm (T i) (basisVector _),SymSq.dual_symm (T j) (basisVector _),
      SymSq.dual_basis]
    linear_combination c j * T j j * (pow_sub_one_mul (by omega : lastDegree H ≠ 0) t)
  intro k hki hkj
  simp [axis_delta,hki,hkj,zero_pow (by omega : lastDegree H-1 ≠ 0)]

end FiniteHilbert.Terminal
