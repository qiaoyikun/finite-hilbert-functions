import FiniteHilbert.DenseGcd
import FiniteHilbert.DenseMultiplicity

/-! Iterated gcds of a polynomial and its successive reduced derivatives. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K L : Type*} [Field K] [Field L] {n i j m r : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {φ : K →+* ℂ}


def diff (n : ℕ) (a : ℕ → K) : ℕ → K :=
  fun i ↦ if i < n then a (i+1) * (i+1 : K) else 0

theorem reads_diff (h : Reads φ n a p) :
    Reads φ n (diff n a) (derivative p) := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h.bound),?_⟩
  intro i hi
  simp only [diff,coeff_derivative]
  split
  · rw [map_mul,h.coeff _ (by omega),map_add,map_natCast,map_one]
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.bound (by omega)),map_zero,zero_mul]

variable [DecidableEq K]

def layer (n : ℕ) (a : ℕ → K) : ℕ → ℕ → K
  | 0 => a
  | i+1 =>
    let b := layer n a i
    get (gcdVector n b (diff n b))

theorem reads_layer (h : Reads φ n a p) (hp : p ≠ 0) (i : ℕ) :
    ∃ s, Reads φ n (layer n a i) s ∧ s ≠ 0 ∧
      ∀ z, rootMultiplicity z s = rootMultiplicity z p - i := by
  induction i with
  | zero => exact ⟨p,h,hp,fun _ ↦ rfl⟩
  | succ i ih =>
    obtain ⟨s,hs,hn,hw⟩ := ih
    obtain ⟨t,ht,hc⟩ := gcdVector_correct hs (reads_diff hs)
    refine ⟨t,ht,hc.nonzero hn,fun z ↦ ?_⟩
    rw [hc.derivative hn,hw,Nat.sub_sub]

end FiniteHilbert.Dense
