import FiniteHilbert.MarkedSizeCount

/-! Cancel the odd shifts and sum the contributions of consecutive triples. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open Deformation
open scoped Classical PartitionOrder

variable {n m p q r k l : ℕ} {P Q R : Nat.Partition n}

theorem shift_zero (h : n < k) : shiftCount n k = 0 := if_neg h.not_ge

theorem double_range (f : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range (2*n), f k = ∑ k ∈ Finset.range n, (f (2*k) + f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    omega

theorem odd_even_shifts (n : ℕ) :
    ∑ k ∈ Finset.range n, shiftCount n (k+1) =
      (∑ k ∈ Finset.range n, shiftCount n (2*k+1)) +
        ∑ k ∈ Finset.range n, shiftCount n (2*(k+1)) := by
  have h : (Finset.range n) ⊆ Finset.range (2*n) := Finset.range_mono (by omega)
  rw [Finset.sum_subset h (fun k _ hk ↦ shift_zero (by
    simp only [Finset.mem_range] at hk; omega)),double_range,Finset.sum_add_distrib]
  simp only [Nat.mul_succ]

theorem triple_shifts (n : ℕ) :
    ∑ k ∈ Finset.range n, Nat.card (AtTriple n k) =
      ∑ k ∈ Finset.range n, shiftCount n (3*(k+1)) := by
  have h : Nat.card (AtTriple n n) = 0 := by
    cases n with
    | zero => exact triple_zero _
    | succ n => rw [triple_succ,shift_zero (by omega)]
  have ht := Finset.sum_range_succ' (fun k ↦ Nat.card (AtTriple n k)) n
  simpa only [Finset.sum_range_succ,h,triple_zero,add_zero,triple_succ] using ht

end FiniteHilbert.Segre.Collision
