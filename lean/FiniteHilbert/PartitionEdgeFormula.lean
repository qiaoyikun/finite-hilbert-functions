import FiniteHilbert.PartitionEdgeSums

/-! The number of dominance covers is the sum over shifts by two and three. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open Deformation
open scoped Classical PartitionOrder

variable {n m p q r k l : ℕ} {P Q R : Nat.Partition n}

def edgeSum (n : ℕ) :=
  ∑ k ∈ Finset.range n, (shiftCount n (2*(k+1)) + shiftCount n (3*(k+1)))

theorem partition_edge_formula (n : ℕ) : partEdges n = edgeSum n := by
  have h := size_balance n
  rw [odd_even_shifts,triple_shifts] at h
  rw [edgeSum,Finset.sum_add_distrib]
  omega

theorem edge_sum_zero : edgeSum 0 = 0 := by simp [edgeSum]

theorem edge_sum_one : edgeSum 1 = 0 := by simp [edgeSum,shiftCount]

end FiniteHilbert.Segre.Collision
