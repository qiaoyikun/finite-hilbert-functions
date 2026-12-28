import FiniteHilbert.LongScalarTargets
import FiniteHilbert.LongScalarArcs

/-! Scaling the roots, scaling the argument, and scaling the polynomial. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}
open Polynomial Filter

variable (hd : 2 ≤ d) (hl : d < e)

theorem coalesce (hr : r ≤ d-2) (u : Vec r) :
    monoClass hd hl.le r ≤ algebra hd hl.le u := by
  have h : atPolynomial hd hl.le (split ((0 : ℂ) • u)) ≤ algebra hd hl.le u := by
    apply arc hd hl.le (F := fun t ↦ split (t • u)) (fun t ↦ by simpa using hr)
    · intro z
      simp only [split_eval,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg,← mul_neg]
      exact prod_curve (f := fun i t ↦ z+t*(-u i)) (fun i ↦
        (ScalarCurve.const _).add (ScalarCurve.param.mul (ScalarCurve.const _))) _
    intro t ht
    symm
    exact (algebra_eq hd hl hr).mpr ⟨0,t,Equiv.refl _,ht,fun i ↦ by simp⟩
  rw [zero_smul] at h
  exact h

theorem to_constant (hr : r ≤ d-2) : monoClass hd hl.le 0 ≤ monoClass hd hl.le r := by
  let F := fun t : ℂ ↦ (1 + C t * Polynomial.X)^r
  have hF (t : ℂ) : (F t).natDegree ≤ d-2 := by
    have he : (1 + C t * Polynomial.X).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ he).trans (by simpa using hr))
  have h : atPolynomial hd hl.le (F 0) ≤ monoClass hd hl.le r := by
    apply arc hd hl.le hF
    · intro z
      simp only [F,eval_pow,eval_add,eval_one,eval_mul,eval_C,eval_X]
      exact ((ScalarCurve.const _).add (ScalarCurve.param.mul (ScalarCurve.const _))).pow _
    intro t ht
    exact (atPolynomial_eq hd hl (hF t) (by simpa using hr)).mpr
      ⟨1,t,1,ht,one_ne_zero,fun z ↦ by simp [F,split_eval]⟩
  simpa [mono_polynomial,F] using h

theorem origin_le_constant : origin hd hl.le ≤ monoClass hd hl.le 0 := by
  have h : atPolynomial hd hl.le (C 0) ≤ monoClass hd hl.le 0 := by
    apply arc hd hl.le (F := C) (fun _ ↦ by simp)
    · intro z
      simpa only [eval_C] using ScalarCurve.param
    intro t ht
    symm
    exact (atPolynomial_eq hd hl (by simp) (by simp)).mpr
      ⟨0,1,t,one_ne_zero,ht,fun z ↦ by simp [split_eval]⟩
  rw [map_zero] at h
  exact h

end FiniteHilbert.LongScalar
