import FiniteHilbert.QuadraticStates

/-!
# Symmetry and stabilization with dimensions

Complement preserves all run lengths. For weight r ≤ n, the first
n-r bits are forced to be zero. Adding them contributes a single
linear correction to the dimension, depending on the leading zero run.
-/

open Finset
namespace FiniteHilbert.Monomial.Quadratic

variable {n q r : ℕ}

def complement (n : ℕ) : Bits n ≃ Bits n where
  toFun v i := !v i
  invFun v i := !v i
  left_inv _ := funext fun _ ↦ Bool.not_not _
  right_inv _ := funext fun _ ↦ Bool.not_not _

theorem complement_push (v : Bits n) (b : Bool) :
    complement (n+1) (push b v) = push (!b) (complement n v) := by
  funext i
  cases i using Fin.cases <;> simp [complement,push]

theorem weight_complement (v : Bits n) :
    weight (complement n v) + weight v = total n := by
  induction v using bits_induction with
  | nil v => rfl
  | step b v ih =>
    rw [complement_push,weight_push,weight_push,total_succ]
    cases b <;> simp <;> omega

theorem run_complement (v : Bits n) (b : Bool) :
    run (!b) (complement n v) = run b v := by
  induction v using bits_induction with
  | nil v => rfl
  | step c v ih =>
    rw [complement_push,run_push,run_push,ih]
    cases b <;> cases c <;> rfl

theorem dim_complement (v : Bits n) : dim (complement n v) = dim v := by
  induction v using bits_induction with
  | nil v => rfl
  | step b v ih => rw [complement_push,dim_push,run_complement,ih,dim_push]

def padded (a : ℕ) (v : Bits n) := dim v + a * (n-run false v)

theorem padded_push (a : ℕ) (v : Bits n) :
    padded a (push false v) = padded (a+1) v := by
  rw [padded,padded,dim_push,run_push,if_pos rfl,Nat.add_sub_add_right,Nat.succ_mul]
  omega

noncomputable def distribution (n q a : ℕ) (f : ℕ → ℕ) :=
  ∑ v : Bits n, if weight v = q then f (padded a v) else 0

variable (f : ℕ → ℕ)

theorem reflect (h : q+r = total n) :
    distribution n q 0 f = distribution n r 0 f := by
  unfold distribution
  apply Fintype.sum_equiv (complement n)
  intro v
  have he : weight v = q ↔ weight (complement n v) = r := by
    have := weight_complement v
    omega
  simp only [padded,zero_mul,add_zero,dim_complement,he]

theorem beyond (h : total n < q) : distribution n q 0 f = 0 := by
  apply sum_eq_zero
  intro v _
  have := weight_complement v
  exact if_neg (by omega)

theorem strip_zero (h : q ≤ n) (a : ℕ) :
    distribution (n+1) q a f = distribution n q (a+1) f := by
  rw [distribution,sum_push]
  have he (v : Bits n) : weight (push true v) ≠ q := by
    simp [weight_push]
    omega
  simp only [if_neg (he _),sum_const_zero,zero_add,padded_push]
  apply sum_congr rfl
  intro v _
  simp [padded_push]

theorem stabilize_dimension (h : q ≤ n) (a : ℕ) :
    distribution n q a f = distribution q q (n-q+a) f := by
  induction n, h using Nat.le_induction generalizing a with
  | base => simp
  | succ n h ih =>
    rw [strip_zero f h,ih]
    congr 1
    omega

theorem reduce_dimension (h : q ≤ total n) :
    let k := min q (total n-q)
    distribution n q 0 f = distribution (min n k) k (n-k) f := by
  intro k
  have he : distribution n q 0 f = distribution n k 0 f := by
    rcases Nat.le_total q (total n-q) with hl|hl
    · rw [show k = q from min_eq_left hl]
    rw [show k = total n-q from min_eq_right hl]
    exact reflect f (by omega)
  rw [he]
  rcases Nat.le_total k n with hl|hl
  · rw [min_eq_right hl,stabilize_dimension f hl,add_zero]
  rw [min_eq_left hl,Nat.sub_eq_zero_of_le hl]

end FiniteHilbert.Monomial.Quadratic
