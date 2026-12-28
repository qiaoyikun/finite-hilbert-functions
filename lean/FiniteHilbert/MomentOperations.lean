import FiniteHilbert.MomentShift

/-! Bounded products by Horner's method. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d n k i : ℕ}
variable {φ : K →+* L} {u : Fin d → L} {a b : ℕ → K}

variable {A B : Array K} {z : L}
variable {S : System d K}

def System.horner (S : System d K) (A B : Array K) : ℕ → Array K
  | 0 => const d 0
  | k+1 => plus d (S.timesX (S.horner A B k)) (scale d (get A (d-(k+1))) B)

def System.mul (S : System d K) (A B : Array K) := S.horner A B d

theorem Represents.horner (h : Represents φ S u) (i : Fin d) (A B : Array K)
    (hk : k ≤ d) :
    val d φ (u i) (S.horner A B k) =
      (∑ j ∈ Finset.range k, φ (get A (d-k+j)) * u i ^ j) * val d φ (u i) B := by
  have hd : 0 < d := by have := i.isLt; omega
  induction k with
  | zero => simp [System.horner,val_const hd]
  | succ k ih =>
    rw [System.horner,val_plus,h.timesX,val_scale,ih (by omega),Finset.sum_range_succ',
      add_mul,Nat.add_zero,pow_zero,mul_one,← mul_assoc]
    congr 1
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show d-(k+1)+(j+1) = d-k+j by omega,pow_succ]
    ring

theorem Represents.mul (h : Represents φ S u) (i : Fin d) (A B : Array K) :
    val d φ (u i) (S.mul A B) = val d φ (u i) A * val d φ (u i) B := by
  simpa only [Nat.sub_self,Nat.zero_add] using h.horner i A B le_rfl

def System.pow (S : System d K) (A : Array K) : ℕ → Array K
  | 0 => const d 1
  | k+1 => S.mul (S.pow A k) A

theorem Represents.pow (h : Represents φ S u) (i : Fin d) (A : Array K) (k : ℕ) :
    val d φ (u i) (S.pow A k) = (val d φ (u i) A)^k := by
  induction k with
  | zero => rw [System.pow,val_const (by have := i.isLt; omega),map_one,pow_zero]
  | succ k ih => rw [System.pow,h.mul,ih,pow_succ]

def sum (d : ℕ) (f : ℕ → Array K) : ℕ → Array K
  | 0 => const d 0
  | k+1 => plus d (sum d f k) (f k)

theorem val_sum (hd : 0 < d) (f : ℕ → Array K) (k : ℕ) :
    val d φ z (sum d f k) = ∑ j ∈ Finset.range k, val d φ z (f j) := by
  induction k with
  | zero => simp [sum,val_const hd]
  | succ k ih => rw [sum,val_plus,ih,Finset.sum_range_succ]

end FiniteHilbert.Moments
