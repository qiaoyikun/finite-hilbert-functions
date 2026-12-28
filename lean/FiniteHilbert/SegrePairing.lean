import FiniteHilbert.SegreJordan
import Mathlib.LinearAlgebra.Dual.Basis

/-! The anti-diagonal pairing is nondegenerate and makes the block self-adjoint. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K : Type*} [Field K] {m : ℕ}

def anti (K : Type*) [Field K] (m : ℕ) : (Fin m → K) →ₗ[K] Dual K (Fin m → K) :=
  LinearMap.mk₂ K (fun x y ↦ ∑ i : Fin m, x i * y i.rev)
    (by intros; simp [add_mul,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_assoc])
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_left_comm])

theorem anti_apply (x y : Fin m → K) :
    anti K m x y = ∑ i : Fin m, x i*y i.rev := rfl

theorem anti_symm (x y : Fin m → K) : anti K m x y = anti K m y x := by
  rw [anti_apply,anti_apply,← Equiv.sum_comp (Fin.revPerm (n := m)) (fun i ↦ y i*x i.rev)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change x i*y i.rev = y i.rev*x i.rev.rev
    rw [Fin.rev_rev,mul_comm]

theorem anti_left (x : Fin m → K) (i : Fin m) :
    anti K m (Pi.single i 1) x = x i.rev := by
  simp [anti_apply,Pi.single_apply]

theorem anti_injective (K : Type*) [Field K] (m : ℕ) :
    Function.Injective (anti K m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  funext i
  have he := anti_left x i.rev
  rw [anti_symm,hx,LinearMap.zero_apply,Fin.rev_rev] at he
  exact he.symm

theorem anti_step (x y : Fin m → K) :
    anti K m (step K m x) y = anti K m x (step K m y) := by
  have hl : (anti K m).comp (step K m) = (anti K m).compl₁₂ id (step K m) := by
    apply (Pi.basisFun K (Fin m)).ext
    intro i
    apply (Pi.basisFun K (Fin m)).ext
    intro j
    simp only [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.compl₁₂_apply,id_apply]
    rw [anti_symm,anti_left,anti_left]
    simp only [step,coe_mk,AddHom.coe_mk,Pi.single_apply]
    split_ifs <;> first | rfl | (simp only [Fin.ext_iff,Fin.val_rev] at *; omega)
  exact DFunLike.congr_fun (DFunLike.congr_fun hl x) y

theorem anti_jordan (t : K) (x y : Fin m → K) :
    anti K m (jordan t m x) y = anti K m x (jordan t m y) := by
  simp only [jordan,add_apply,smul_apply,End.one_apply,map_add,map_smul,anti_step]

end FiniteHilbert.Segre
