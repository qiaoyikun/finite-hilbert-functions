import FiniteHilbert.ConsecutiveTriples
import FiniteHilbert.MarkedPartitionEdges

/-! Remove the contribution of consecutive pairs and restore triples. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open Deformation
open scoped Classical PartitionOrder

variable {n m p q r k l : ℕ} {P Q R : Nat.Partition n}

theorem marked_balance (n k : ℕ) :
    Nat.card (MarkedPart n k) + Nat.card (AtPair n k) =
      Nat.card (AtSize n k) + Nat.card (AtTriple n k) := by
  unfold MarkedPart AtPair AtSize AtTriple
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp only [transfer_part,Nat.add_sub_cancel,show k+1-2 = k-1 by omega,
    show 2 ≤ k+1 ↔ 0 < k by omega]
  by_cases hp : k+1 ∈ P.parts
  · by_cases h : HasPart P k <;> simp [hp,h,add_comm]
  simp [hp]

theorem size_balance (n : ℕ) :
    partEdges n + ∑ k ∈ Finset.range n, shiftCount n (2*k+1) =
      (∑ k ∈ Finset.range n, shiftCount n (k+1)) +
        ∑ k ∈ Finset.range n, Nat.card (AtTriple n k) := by
  rw [partEdges_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← atPair_count,← atSize_count,marked_balance]

end FiniteHilbert.Segre.Collision
