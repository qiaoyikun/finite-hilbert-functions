import FiniteHilbert.IndexPartitionRecurrence
import FiniteHilbert.PartitionTableRow

/-! Compute bounded-length partition numbers by iterating the existing array update. -/
namespace FiniteHilbert.Segre.Kronecker

open BinaryForms.Exact
variable {L M : List ℕ} {c d : ℕ}
open Collision
variable {i N : ℕ}

def lengthRows (N : ℕ) : ℕ → Array ℕ
  | 0 => (Array.range (N+1)).map fun j ↦ if j = 0 then 1 else 0
  | c+1 => countRow (lengthRows N c) (c+1) (N+1)

theorem lengthRows_spec (c : ℕ) (hi : i ≤ N) :
    (lengthRows N c).getD i 0 = (indexPartitions c i).card := by
  induction c generalizing i with
  | zero =>
    rw [lengthRows,Array.getD_eq_getD_getElem?,Array.getElem?_map,
      Array.getElem?_eq_getElem (by rw [Array.size_range]; omega),Array.getElem_range,
      partition_base]
    rfl
  | succ c ih =>
    rw [lengthRows]
    exact countRow_eval (Nat.succ_pos c)
      (P := fun j ↦ (indexPartitions c j).card)
      (Q := fun j ↦ (indexPartitions (c+1) j).card)
      (partition_step c) (fun j hj ↦ ih (by omega)) i (by omega)

theorem indexPartitions_min (c d : ℕ) :
    indexPartitions (min c d) d = indexPartitions c d := by
  ext L
  rw [mem_indexPartitions,mem_indexPartitions]
  refine and_congr_right fun h ↦ ?_
  have := List.length_le_sum_of_one_le L h.positive
  rw [h.sum] at this
  omega

def lengthCount (c d : ℕ) := (lengthRows d (min c d)).getD d 0

theorem lengthCount_spec (c d : ℕ) : lengthCount c d = (indexPartitions c d).card := by
  rw [lengthCount,lengthRows_spec _ le_rfl,indexPartitions_min]

def exactLengthCount (c d : ℕ) := if c ≤ d then lengthCount c (d-c) else 0

theorem exactLengthCount_spec (c d : ℕ) : exactLengthCount c d = (fullLength c d).card := by
  simp only [exactLengthCount,lengthCount_spec,fullLength_card]

end FiniteHilbert.Segre.Kronecker
