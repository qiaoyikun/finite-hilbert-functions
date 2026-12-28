import FiniteHilbert.PartitionLayerCounts
import FiniteHilbert.SimpleRegularCover

/-! The exact number of regular specializations of every cyclic two-root class. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}

def pairCount (m r : ℕ) :=
  if m = r then (partCount m + 1).choose 2 else partCount m * partCount r

theorem cyclic_count (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    (regularBelow (cyclicPair hm (by omega : m < n))).ncard =
      (partCount n - 1) + pairCount m r := by
  rw [pair_range hm hr hs,Set.ncard_union_eq (pair_disjoint hm hr hs),one_count,pairCount]
  split
  · subst r
    rw [duo_count_eq]
  rw [duo_count_ne hm hr hs ‹m ≠ r›]

theorem first_count (hn : 3 ≤ n) :
    (regularBelow (firstPair hn)).ncard = (partCount n - 1) + partCount (n-1) := by
  rw [firstPair,cyclic_count (r := n-1) _ (by omega) (by omega),pairCount,
    if_neg (show 1 ≠ n-1 by omega),partCount_one,one_mul]

end FiniteHilbert.Segre.Collision
