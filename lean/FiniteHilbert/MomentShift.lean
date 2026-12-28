import FiniteHilbert.MomentValues

/-! Multiplication by the variable modulo the supplied monic polynomial. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d n k i : ℕ}
variable {φ : K →+* L} {u : Fin d → L} {a b : ℕ → K}

variable {A B : Array K} {z : L}
variable {S : System d K}

def System.timesX (S : System d K) (A : Array K) :=
  save d fun i ↦ (if i = 0 then 0 else get A (i-1)) - get A (d-1) * S.coeff (d-i)

theorem Represents.evaluate (h : Represents φ S u) (i : Fin d) :
    ∑ j ∈ Finset.range d, φ (S.coeff (d-j)) * (u i)^j = -u i ^ d := by
  refine Eq.trans ?_ (root_equation u i)
  apply Finset.sum_congr rfl
  intro j _
  rw [h.coeff _ (Nat.sub_le _ _)]

theorem truncated (hd : 0 < d) (A : Array K) :
    (∑ i ∈ Finset.range d, φ (if i = 0 then 0 else get A (i-1)) * z^i) +
      φ (get A (d-1)) * z^d = z * val d φ z A := by
  cases d with
  | zero => omega
  | succ n =>
    rw [Finset.sum_range_succ',val,Finset.sum_range_succ,mul_add,Finset.mul_sum]
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,ite_true,map_zero,zero_mul,add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ]; ring
    rw [pow_succ]
    ring

theorem Represents.timesX (h : Represents φ S u) (i : Fin d) (A : Array K) :
    val d φ (u i) (S.timesX A) = u i * val d φ (u i) A := by
  rw [System.timesX,val_save]
  simp only [map_sub,map_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib]
  rw [← Finset.mul_sum,h.evaluate,mul_neg,sub_neg_eq_add]
  exact truncated (by have := i.isLt; omega) _

def System.variableValue (S : System d K) := S.timesX (const d 1)

theorem Represents.variableValue (h : Represents φ S u) (i : Fin d) :
    val d φ (u i) S.variableValue = u i := by
  rw [System.variableValue,h.timesX,val_const (by have := i.isLt; omega),map_one,mul_one]

end FiniteHilbert.Moments
