import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! Newton's recurrence for descending coefficients, in both directions. -/
noncomputable section
open Polynomial
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d k : ℕ}

def characteristic (u : Fin d → K) : K[X] :=
  ∏ i, (1 - C (u i) * X)

def omitFactor (u : Fin d → K) (i : Fin d) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, (1 - C (u j) * X)

def powerSum (u : Fin d → K) (k : ℕ) : K := ∑ i, u i ^ k

theorem factor (u : Fin d → K) (i : Fin d) :
    characteristic u = (1 - C (u i) * X) * omitFactor u i :=
  (Finset.mul_prod_erase _ (fun j ↦ 1 - C (u j) * X) (Finset.mem_univ i)).symm

theorem constant_coeff (u : Fin d → K) : (characteristic u).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [characteristic,eval_prod]

theorem power_zero (u : Fin d → K) : powerSum u 0 = d := by
  simp [powerSum]

theorem differential (u : Fin d → K) :
    derivative (characteristic u) = ∑ i, -(C (u i) * omitFactor u i) := by
  let f := fun i ↦ 1 - C (u i) * X
  have he : derivative (characteristic u) = ∑ i, omitFactor u i * derivative (f i) :=
    derivative_prod (s := (Finset.univ : Finset (Fin d)).val) (f := f)
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [show f i = 1 - C (u i) * X from rfl,derivative_sub,derivative_one,
    derivative_mul,derivative_C,zero_mul,derivative_X,mul_one,zero_add,zero_sub,mul_neg,mul_comm]



theorem omit_coeff (u : Fin d → K) (i : Fin d) (k : ℕ) :
    (omitFactor u i).coeff k = ∑ j ∈ Finset.range (k+1),
      (characteristic u).coeff j * u i ^ (k-j) := by
  induction k with
  | zero =>
    rw [factor u i,sub_mul,one_mul,mul_assoc]
    simp [coeff_sub,coeff_C_mul]
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one]
    have he : (characteristic u).coeff (k+1) =
        (omitFactor u i).coeff (k+1) - u i * (omitFactor u i).coeff k := by
      rw [factor u i,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul]
    rw [he,ih,Finset.mul_sum,← add_sub_assoc,eq_sub_iff_add_eq,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [show k+1-j = k-j+1 by have := Finset.mem_range.mp hj; omega,pow_succ]
    ring



theorem convolution (u : Fin d → K) (k : ℕ) :
    ∑ j ∈ Finset.range (k+1), (characteristic u).coeff j * powerSum u (k+1-j) =
      -((k:K)+1) * (characteristic u).coeff (k+1) := by
  have he := congrArg (fun q : K[X] ↦ q.coeff k) (differential u)
  simp only [coeff_derivative,finset_sum_coeff,coeff_neg,coeff_C_mul,Finset.sum_neg_distrib] at he
  rw [neg_mul,mul_comm,he,neg_neg]
  simp only [powerSum,omit_coeff,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [show k+1-j = k-j+1 by have := Finset.mem_range.mp hj; omega,pow_succ]
  ring

theorem newton (u : Fin d → K) (k : ℕ) :
    powerSum u (k+1) + ∑ i ∈ Finset.range k,
      (characteristic u).coeff (i+1) * powerSum u (k-i) =
        -((k:K)+1) * (characteristic u).coeff (k+1) := by
  have h := convolution u k
  rw [Finset.sum_range_succ',constant_coeff,one_mul,Nat.sub_zero,add_comm] at h
  simpa only [Nat.add_sub_add_right] using h

end FiniteHilbert.Moments
