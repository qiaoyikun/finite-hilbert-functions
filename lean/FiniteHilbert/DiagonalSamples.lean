import FiniteHilbert.DiagonalRelations

/-!
# Recover diagonal coefficients by evaluation on the coordinate axes
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (hd : 2 ≤ lastDegree H)
variable {n : ℕ}


theorem dot_sum (x y : Vec n) : SymSq.dual n x y = ∑ i, x i * y i := by
  conv_lhs => rw [← expand x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,SymSq.dual_basis]

theorem axis_delta (i j : Fin n) : basisVector i j = if j = i then 1 else 0 :=
  Pi.single_apply _ _ _

theorem axis_sum (i : Fin n) : ∑ j, basisVector i j = 1 := by
  simp [axis_delta]

variable (c : Vec (embDim H)) (T : Fin (embDim H) → Vec (embDim H))

include hd in
theorem axis_diagonal (i : Fin (embDim H)) :
    sample (basisVector i) (diagonal H c) = c i := by
  rw [sample_diagonal,Finset.sum_eq_single i]
  · simp [axis_delta]
  · intro j _ hj
    simp [axis_delta,hj,zero_pow (by omega : lastDegree H ≠ 0)]
  simp

theorem axis_variation (i : Fin (embDim H)) :
    sample (basisVector i) (variation hd c T) = c i * T i i := by
  rw [sample_variation,Finset.sum_eq_single i]
  · rw [SymSq.dual_symm,SymSq.dual_basis]
    simp [axis_delta]
  · intro j _ hj
    simp [axis_delta,hj,zero_pow (by omega : lastDegree H-1 ≠ 0)]
  simp

include hd in
theorem diagonal_injective : Function.Injective (diagonal H) := by
  intro x y h
  funext i
  rw [← axis_diagonal hd x i,h,axis_diagonal hd y i]

theorem variation_difference (y : Vec (embDim H)) (i j : Fin (embDim H)) :
    sample y (variation hd (basisVector i - basisVector j) T) =
      y i ^ (lastDegree H-1) * SymSq.dual _ (T i) y -
      y j ^ (lastDegree H-1) * SymSq.dual _ (T j) y := by
  rw [sample_variation]
  simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,axis_delta,ite_mul,one_mul,zero_mul]
  simp

end FiniteHilbert.Terminal
