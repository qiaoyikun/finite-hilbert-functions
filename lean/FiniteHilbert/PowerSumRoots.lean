import FiniteHilbert.PowerSumIdentity
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Evaluate descending coefficients at a known root, possibly zero. -/
noncomputable section
open Polynomial
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d k : ℕ}

theorem prod_bound (u : Fin d → K) (s : Finset (Fin d)) :
    (∏ i ∈ s, (1-C (u i)*X)).natDegree ≤ s.card := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ s, (1:ℕ) := by
      refine Finset.sum_le_sum fun i _ ↦ (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact natDegree_mul_le.trans (by simp)
    _ = s.card := by simp

theorem bound (u : Fin d → K) : (characteristic u).natDegree ≤ d := by
  simpa using prod_bound u Finset.univ

theorem characteristic_ne (u : Fin d → K) : characteristic u ≠ 0 := by
  intro h
  have e := constant_coeff u
  simp [h] at e

theorem vanish_nonzero (u : Fin d → K) (i : Fin d) (hi : u i ≠ 0)
    (hn : (characteristic u).natDegree ≤ k) :
    ∑ j ∈ Finset.range (k+1), (characteristic u).coeff j * u i ^ (k-j) = 0 := by
  have he : (characteristic u).eval (u i)⁻¹ = 0 := by
    rw [factor u i]
    simp [hi]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)] at he
  calc
    _ = (u i)^k * ∑ j ∈ Finset.range (k+1), (characteristic u).coeff j * (u i)⁻¹ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [pow_sub₀ _ hi (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),inv_pow]
      ring
    _ = 0 := by rw [he,mul_zero]

theorem vanish (u : Fin d → K) (i : Fin d) :
    ∑ j ∈ Finset.range (d+1), (characteristic u).coeff j * u i ^ (d-j) = 0 := by
  by_cases hi : u i ≠ 0
  · exact vanish_nonzero u i hi (bound u)
  have h0 := not_not.mp hi
  have hb : (characteristic u).natDegree < d := by
    have ho := prod_bound u (Finset.univ.erase i)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at ho
    rw [factor u i,h0,map_zero,zero_mul,sub_zero,one_mul]
    exact lt_of_le_of_lt ho (by have := i.isLt; omega)
  rw [Finset.sum_range_succ,coeff_eq_zero_of_natDegree_lt hb,zero_mul,add_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [h0,zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hj)).ne',mul_zero]



theorem root_equation (u : Fin d → K) (i : Fin d) :
    ∑ j ∈ Finset.range d, (characteristic u).coeff (d-j) * u i ^ j = -u i ^ d := by
  have h := vanish u i
  rw [← Finset.sum_range_reflect,Finset.sum_range_succ] at h
  simp only [Nat.add_sub_cancel,Nat.sub_self,constant_coeff,one_mul] at h
  refine (Finset.sum_congr rfl (fun j hj ↦ ?_)).trans (eq_neg_of_add_eq_zero_left h)
  rw [Nat.sub_sub_self (Finset.mem_range.mp hj).le]

theorem inverse_value (u : Fin d → K) (i : Fin d)
    (hk : (characteristic u).natDegree = k) :
    let c := (characteristic u).coeff
    let y := -(∑ j ∈ Finset.range k, c j * u i ^ (k-1-j)) / c k
    u i * y^2 = (u i)⁻¹ := by
  dsimp only
  by_cases hi : u i = 0
  · simp [hi]
  have hc : (characteristic u).coeff k ≠ 0 := by
    rw [← hk]
    exact leadingCoeff_ne_zero.mpr (characteristic_ne u)
  have he := vanish_nonzero u i hi hk.le
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one] at he
  let b := ∑ j ∈ Finset.range k, (characteristic u).coeff j * u i ^ (k-1-j)
  have hb : u i * b + (characteristic u).coeff k = 0 := by
    refine Eq.trans ?_ he
    unfold b
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show k-j = k-1-j+1 by have := Finset.mem_range.mp hj; omega,pow_succ]
    ring
  have hy : -b / (characteristic u).coeff k = (u i)⁻¹ := by
    field_simp
    linear_combination -hb
  rw [hy]
  field_simp
  ring

end FiniteHilbert.Moments
