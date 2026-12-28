import FiniteHilbert.MomentTrace
import Mathlib.Algebra.Polynomial.Div

/-! Contract the trace columns with a divided difference, in any field. -/
open Polynomial
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d n k : ℕ}
variable {q : K[X]} {z y : K} {x v : Fin d → K} {i : Fin d}

def mixed (x v : Fin d → K) (k : ℕ) : K := ∑ i, x i ^ k * v i

def divided (n : ℕ) (a : ℕ → K) (z : K) (k : ℕ) : K :=
  ∑ r ∈ Finset.Icc (k+1) n, z ^ (r - (k+1)) * a r

def contract (n : ℕ) (a m : ℕ → K) (z : K) : K :=
  ∑ k ∈ Finset.range n, divided n a z k * m k

theorem contract_map (φ : K →+* L) (z : K) {a m : ℕ → K} {b p : ℕ → L}
    (ha : ∀ j ≤ n, φ (a j) = b j) (hm : ∀ j < n, φ (m j) = p j) :
    φ (contract n a m z) = contract n b p (φ z) := by
  simp only [contract,divided,map_sum,map_mul,map_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hm _ (Finset.mem_range.mp hj)]
  refine congrArg (· * p j) (Finset.sum_congr rfl fun r hr ↦ ?_)
  rw [ha _ (Finset.mem_Icc.mp hr).2]

theorem contract_eval (hd : 0 < q.natDegree) (x v : Fin d → K) (z : K) :
    contract q.natDegree q.coeff (mixed x v) z =
      ∑ i, (q /ₘ (Polynomial.X-C z)).eval (x i) * v i := by
  have hl : (q /ₘ (Polynomial.X-C z)).natDegree < q.natDegree := by
    rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]
    omega
  simp only [contract,mixed,eval_eq_sum_range' hl,coeff_divByMonic_X_sub_C,
    divided,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

end FiniteHilbert.Moments
