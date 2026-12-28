import FiniteHilbert.FiniteRankCounts
import FiniteHilbert.IndexCoverCounts

/-! There is one class and no internal edge for a feasible residual bound zero or one. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}

open Collision

theorem Fits.unique_list (h : Fits n b m) (ht : 3*b-2*m ≤ 1) :
    rankStratum n b m = indexSet n (shortIndices (n-m) (m-b)) (3*b-2*m) := by
  apply Set.Subset.antisymm _ h.short
  intro x hx
  exact (finite_lists hx (by omega)).resolve_right (fun t ↦ ht.not_gt t.2.1)

theorem Fits.unique_class (h : Fits n b m) (ht : 3*b-2*m ≤ 1) :
    ∃ x, rankStratum n b m = {x} := by
  have hm : b < m := by unfold Fits at h; omega
  rw [← Set.ncard_eq_one,rank_card h (by omega),rankNumber,regularNumber]
  simp [hm,show 3*b-2*m ≠ 2 by omega,show 3*b-2*m ≠ 3 by omega,
    show ¬ 2 ≤ 3*b-2*m by omega]

theorem Fits.no_edges (h : Fits n b m) (ht : 3*b-2*m ≤ 1) :
    inside (rankStratum n b m) = 0 := by
  rw [h.unique_list ht,index_ambient_edges h.cost (by omega)]
  simp [regularEdges,show 3*b-2*m ≠ 2 by omega,show 3*b-2*m ≠ 3 by omega,
    show ¬ 2 ≤ 3*b-2*m by omega]

end FiniteHilbert.Segre.Kronecker
