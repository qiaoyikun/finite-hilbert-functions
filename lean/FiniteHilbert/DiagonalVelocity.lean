import FiniteHilbert.QuadraticLine
import FiniteHilbert.MonomialCoordinates

/-!
# The differential at a diagonal quadric

Its image is the kernel of restriction to the last n − r coordinates.
The off-diagonal and diagonal terms are handled by the same rank-one map.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq
open OrbitParam

variable {n r : ℕ}

theorem diagonal_velocity (r : ℕ) (T : Endom n) :
    velocity (diagonal n r) T = (2 : ℂ) •
      ∑ i : Fin n, if i.val < r then mul n (T (basisVector i)) (basisVector i) else 0 := by
  rw [velocity_apply,diagonal,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · rw [action_mul,mul_symm (basisVector i),two_smul]
  simp

theorem moving_basis (i j : Fin n) (hi : i.val < r) :
    basis n s(i,j) ∈ LinearMap.range (velocity (diagonal n r)) := by
  let T : Endom n := (LinearMap.proj i).smulRight (basisVector j)
  have ht : T (basisVector i) = basisVector j := by simp [T,basisVector]
  refine ⟨(2 : ℂ)⁻¹ • T,?_⟩
  rw [map_smul,diagonal_velocity,inv_smul_smul₀ two_ne_zero,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [if_pos hi,ht,mul_symm,mul_basis]
  intro k _ hk
  have hz : T (basisVector k) = 0 := by simp [T,basisVector,hk.symm]
  simp [hz]

def lastIndex (n r : ℕ) (i : Fin (n-r)) : Fin n := ⟨r+i.val,by omega⟩

theorem lastIndex_injective (n r : ℕ) : Function.Injective (lastIndex n r) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def trailing (n r : ℕ) : Space n →ₗ[ℂ] Space (n-r) :=
  LinearMap.funLeft ℂ ℂ (Sym2.map (lastIndex n r))

theorem trailing_surjective (n r : ℕ) : Function.Surjective (trailing n r) :=
  (Sym2.map.injective (lastIndex_injective n r)).surjective_comp_right

theorem trailing_apply (z : Space n) (i j : Fin (n-r)) :
    trailing n r z s(i,j) = z s(lastIndex n r i,lastIndex n r j) := rfl

theorem trailing_velocity (r : ℕ) (T : Endom n) :
    trailing n r (velocity (diagonal n r) T) = 0 := by
  funext p
  refine Sym2.inductionOn p fun i j ↦ ?_
  rw [trailing_apply,diagonal_velocity,Pi.smul_apply,Finset.sum_apply,Pi.zero_apply]
  refine smul_eq_zero.mpr (.inr (Finset.sum_eq_zero fun k _ ↦ ?_))
  split
  · have ne (a : Fin (n-r)) : k ≠ lastIndex n r a := by
      intro h
      apply congrArg Fin.val at h
      simp only [lastIndex] at h
      omega
    exact other_coord _ (ne i) (ne j)
  rfl

theorem vanish_trailing {z : Space n} (hz : z ∈ LinearMap.ker (trailing n r))
    {i j : Fin n} (hi : r ≤ i.val) (hj : r ≤ j.val) : z s(i,j) = 0 := by
  have aux (k : Fin n) (hk : r ≤ k.val) : ∃ a, lastIndex n r a = k :=
    ⟨⟨k.val-r,by omega⟩,Fin.ext (Nat.add_sub_of_le hk)⟩
  obtain ⟨a,ha⟩ := aux i hi
  obtain ⟨b,hb⟩ := aux j hj
  rw [← ha,← hb,← trailing_apply (r := r) z a b,LinearMap.mem_ker.mp hz]
  rfl

theorem velocity_range (n r : ℕ) :
    LinearMap.range (velocity (diagonal n r)) = LinearMap.ker (trailing n r) := by
  apply le_antisymm
  · rintro _ ⟨T,rfl⟩
    exact LinearMap.mem_ker.mpr (trailing_velocity r T)
  intro z hz
  rw [← expansion z]
  refine Submodule.sum_mem _ fun p _ ↦ Sym2.inductionOn p fun i j ↦ ?_
  by_cases hi : i.val < r
  · exact Submodule.smul_mem _ _ (moving_basis i j hi)
  by_cases hj : j.val < r
  · rw [Sym2.eq_swap]
    exact Submodule.smul_mem _ _ (moving_basis j i hj)
  rw [vanish_trailing hz (le_of_not_gt hi) (le_of_not_gt hj),zero_smul]
  exact Submodule.zero_mem _

theorem velocity_rank (n r : ℕ) :
    finrank ℂ (LinearMap.range (velocity (diagonal n r))) + (n-r+1).choose 2 =
      (n+1).choose 2 := by
  have hd := (trailing n r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (trailing_surjective n r),finrank_top,dim,dim,
    ← velocity_range,add_comm] at hd
  exact hd

end FiniteHilbert.SymSq
