import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Evaluate a column of polynomials at a linear endomorphism. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

abbrev Col (K : Type*) [Field K] (n : ℕ) := Fin n → K[X]
abbrev Op (K : Type*) [Field K] (n : ℕ) := End K (Fin n → K)

def liftVec : (Fin n → K) →ₗ[K] Col K n where
  toFun x i := C (x i)
  map_add' x y := by ext i : 1; simp
  map_smul' a x := by
    ext i : 1
    simp [Algebra.smul_def,Polynomial.C_eq_algebraMap]
    rw [map_mul]

theorem lift_apply (x : Fin n → K) (i : Fin n) : liftVec x i = C (x i) := rfl

def evaluate (T : Op K n) : Col K n →ₗ[K] (Fin n → K) where
  toFun u := ∑ i, aeval T (u i) (Pi.single i 1)
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.smul_sum]

theorem eval_apply (T : Op K n) (u : Col K n) :
    evaluate T u = ∑ i, aeval T (u i) (Pi.single i 1) := rfl

theorem eval_const (T : Op K n) (x : Fin n → K) : evaluate T (liftVec x) = x := by
  rw [eval_apply]
  funext i
  simp [Finset.sum_apply,lift_apply,aeval_C,Module.algebraMap_end_apply,Pi.single_apply]

theorem eval_mul (T : Op K n) (p : K[X]) (u : Col K n) :
    evaluate T (p • u) = aeval T p (evaluate T u) := by
  simp [eval_apply,map_sum,Module.End.mul_apply]

end FiniteHilbert.PencilIndex
