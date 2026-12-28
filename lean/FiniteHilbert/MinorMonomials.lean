import FiniteHilbert.MinorPolynomial

/-! The homogeneous expansion of a minor, including the point at infinity. -/
noncomputable section
open HilbertModality Module Polynomial
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {F : Forms 2} {p : ℂ[X]}

def mon (k i : ℕ) : Forms 2 :=
  fun z ↦ z (basisVector 0) ^ (k-i) * z (basisVector 1) ^ i

theorem mon_point (k i : ℕ) (x y : ℂ) :
    mon k i (point x y) = x^(k-i)*y^i := by
  simp [mon,point_apply,basisVector,Pi.single_apply]

theorem form_ext {F G : Forms 2}
    (h : ∀ x y : ℂ, F (point x y) = G (point x y)) : F = G := by
  funext z
  rw [← point_eq z]
  exact h _ _

theorem Chart.expand (hp : Chart k F p) :
    F = ∑ i ∈ Finset.range (k+1), p.coeff i • mon k i := by
  apply form_ext
  intro x y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mon_point]
  by_cases hx : x = 0
  · have h0 : point x y = y • point 0 1 := by
      ext v; simp [point_apply,hx]
    rw [h0,hp.scale,← hp.infinity,Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr
      (Nat.lt_succ_self _))]
    · simp [mul_comm]
    intro i hi hn
    have ht : 0 < k-i := by have := Finset.mem_range.mp hi; omega
    rw [hx,zero_pow ht.ne',zero_mul,mul_zero]
  have h1 : point x y = x • point 1 (y/x) := by
    ext v
    simp [point_apply]
    field_simp
    exact mul_comm _ _
  rw [h1,hp.scale,← hp.affine,eval_eq_sum_range' (Nat.lt_succ_of_le hp.degree),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [div_pow,show x^k = x^(k-i)*x^i by rw [← pow_add,Nat.sub_add_cancel hik]]
  field_simp
  ring

end FiniteHilbert.SymSq.Minors
