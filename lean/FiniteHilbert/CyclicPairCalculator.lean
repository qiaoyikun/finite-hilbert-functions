import FiniteHilbert.PartitionCountEdges
import FiniteHilbert.CyclicPairEdges

/-! Evaluate both counts from one partition table, with a separate equal-weight branch. -/
namespace FiniteHilbert.Segre.Collision

variable {n m k i N : ℕ} {prev : Array ℕ}

def pairStats (n m : ℕ) : ℕ × ℕ :=
  let r := n-m
  let a := countTable n
  let pm := a.getD m 0
  let pr := a.getD r 0
  let em := tableEdges a m
  let er := tableEdges a r
  let v := if m = r then (pm+1).choose 2 else pm*pr
  let e := if m = r then em*pm else em*pr + pm*er
  (a.getD n 0 - 1 + v, tableEdges a n - 1 + e + v)

theorem pairStats_spec (hm : 0 < m) (hl : m < n) :
    pairStats n m =
      ((regularBelow (cyclicPair hm hl)).ncard,inside (regularBelow (cyclicPair hm hl))) := by
  have hr : 0 < n-m := by omega
  have hs : m+(n-m) = n := by omega
  rw [cyclic_count hm hr hs,cyclic_edges hm hr hs]
  simp only [pairStats,pairCount,pairEdges,table_spec le_rfl,table_spec hl.le,
    table_spec (Nat.sub_le n m),tableEdges_spec le_rfl,tableEdges_spec hl.le,
    tableEdges_spec (Nat.sub_le n m)]

end FiniteHilbert.Segre.Collision
