import FiniteHilbert.OperatorRowSpace
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Reduce the degree by one using a monic frame minor. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

theorem drop_degree {p q : K[X]} (hp : p.natDegree ≤ k+1) (hq : q.natDegree ≤ k+1)
    (hl : q.coeff (k+1) = 1) : (p - p.coeff (k+1) • q).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [coeff_sub,coeff_smul,smul_eq_mul]
  by_cases he : m = k+1
  · rw [he,hl,mul_one,sub_self]
  have h : k+1 < m := by omega
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),
    coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),mul_zero,sub_zero]

theorem quotient_constant {p q : K[X]} (hd : q ∣ p) (hp : p.natDegree ≤ q.natDegree) :
    ∃ c : K, p = c • q := by
  by_cases h : p = 0
  · exact ⟨0,by rw [zero_smul,h]⟩
  obtain ⟨r,rfl⟩ := hd
  obtain ⟨hq,hr⟩ := mul_ne_zero_iff.mp h
  rw [natDegree_mul hq hr] at hp
  refine ⟨r.coeff 0,?_⟩
  rw [← C_mul',← eq_C_of_natDegree_eq_zero (p := r) (by omega),mul_comm]

end FiniteHilbert.PencilIndex
