import FiniteHilbert.PowerSumArrays
import Mathlib.Algebra.Polynomial.Reverse

/-! Recover a normalized quotient from descending coefficients, without choosing roots. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n d j k r : ℕ}
variable {a b : ℕ → K} {p g q : ℂ[X]}

theorem quotient_coeff (he : q*g = C (g.coeff 0)*p) (hg : g.coeff 0 ≠ 0) (j : ℕ) :
    q.coeff j = p.coeff j -
      (∑ i ∈ Finset.range j, q.coeff i * g.coeff (j-i)) / g.coeff 0 := by
  have h := congrArg (fun f : ℂ[X] ↦ f.coeff j) he
  dsimp only at h
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ q.coeff x * g.coeff y),Finset.sum_range_succ,Nat.sub_self,coeff_C_mul] at h
  rw [eq_sub_iff_add_eq,add_comm,div_add' _ _ _ hg,div_eq_iff hg,h,mul_comm]

def divide (n : ℕ) (a b : ℕ → K) : Array K :=
  Moments.tabulate (a 0) (fun j c ↦
    a (j+1) - (∑ i ∈ Finset.range (j+1), c i * b (j+1-i)) / b 0) n

theorem divide_spec (ha : ∀ i ≤ n, φ (a i) = p.coeff i)
    (hb : ∀ i ≤ n, φ (b i) = g.coeff i)
    (he : q*g = C (g.coeff 0)*p) (hg : g.coeff 0 ≠ 0) (hj : j ≤ n) :
    φ (get (divide n a b) j) = q.coeff j := by
  refine Moments.tabulate_spec (v := q.coeff) ?_ ?_ hj
  · rw [ha _ (Nat.zero_le _),quotient_coeff he hg]
    simp
  intro k hk c hc
  rw [quotient_coeff he hg,map_sub,map_div₀,map_sum,ha _ hk,hb _ (Nat.zero_le _)]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_mul,hc _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),hb _ (by omega)]

end FiniteHilbert.Dense
