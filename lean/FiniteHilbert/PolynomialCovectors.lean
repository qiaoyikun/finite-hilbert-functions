import FiniteHilbert.OperatorRelations
import Mathlib.LinearAlgebra.Dual.Defs

/-! Polynomial extension of a covector and its value on the relation rows. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

def extend (l : Dual K (Fin n → K)) : Dual K[X] (Col K n) :=
  (Pi.basisFun K[X] (Fin n)).constr K[X] fun i ↦ C (l (Pi.single i 1))

theorem extend_single (l : Dual K (Fin n → K)) (i : Fin n) :
    extend l (Pi.single i 1) = C (l (Pi.single i 1)) := by
  unfold extend
  rw [← Pi.basisFun_apply,Basis.constr_basis]

theorem extend_lift (l : Dual K (Fin n → K)) (x : Fin n → K) :
    extend l (liftVec x) = C (l x) := by
  have he : ((extend l).restrictScalars K).comp liftVec =
      (Algebra.linearMap K K[X]).comp l := by
    apply (Pi.basisFun K (Fin n)).ext
    intro i
    have hs : liftVec (Pi.single i 1 : Fin n → K) = Pi.single i 1 := by
      funext j; simp [Pi.single_apply,lift_apply]
    rw [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply,hs,
      extend_single]
    rfl
  exact DFunLike.congr_fun he x

theorem extend_proj (i : Fin n) :
    extend (LinearMap.proj i : Dual K (Fin n → K)) = LinearMap.proj i := by
  apply (Pi.basisFun K[X] (Fin n)).ext
  intro j
  rw [Pi.basisFun_apply,extend_single]
  simp [Pi.single_apply]

theorem eval_relation (T : Op K n) (l : Dual K (Fin n → K)) (x : Fin n → K) (z : K) :
    eval z (extend l (relation T x)) = l (z • x - T x) := by
  simp [relation,extend_lift]
  exact mul_comm _ _

end FiniteHilbert.PencilIndex
