import FiniteHilbert.PartitionCountTable
import FiniteHilbert.PartitionEdgeFormula

/-! An executable edge count from the verified table of partition numbers. -/
namespace FiniteHilbert.Segre.Collision

variable {n m k i N : ℕ} {prev : Array ℕ}

def tableShift (v : Array ℕ) (i s : ℕ) := if s ≤ i then v.getD (i-s) 0 else 0

def tableEdges (v : Array ℕ) (i : ℕ) :=
  ∑ k ∈ Finset.range i, (tableShift v i (2*(k+1)) + tableShift v i (3*(k+1)))

theorem tableShift_spec (hi : i ≤ n) (s : ℕ) :
    tableShift (countTable n) i s = shiftCount i s := by
  unfold tableShift shiftCount
  rw [table_spec (by omega)]

theorem tableEdges_spec (hi : i ≤ n) :
    tableEdges (countTable n) i = partEdges i := by
  rw [partition_edge_formula,tableEdges,edgeSum]
  simp only [tableShift_spec hi]

end FiniteHilbert.Segre.Collision
