import FiniteHilbert.FourRankDiagram
import FiniteHilbert.SevenRankDiagram
import FiniteHilbert.EqualRankOrder
import FiniteHilbert.UniqueRankStratum

/-! Count the ambient Hasse arrows with both endpoints in a finite joint rank stratum. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}

open Collision

def rankEdges (b m : ℕ) :=
  regularEdges (3*b-2*m) + if b < m ∧ 2 ≤ 3*b-2*m then 2 else 0

theorem joint_arrow {d : ℕ} {D : SmallOrder d} (e : D.Vertex ≃o rankStratum n b m)
    (i j : Fin d) :
    Arrow (e (D.enum i)).val (e (D.enum j)).val ↔ j ∈ D.children i := by
  rw [stratum_arrow,Arrow,apply_covBy_apply_iff]
  exact D.edge_iff _ _

theorem joint_ambient (n b m : ℕ) :
    inside (rankStratum n b m) = coverCount (rankStratum n b m) := by
  have he := count_inside (Subtype.val : rankStratum n b m → Classes [1,n,2])
    Subtype.val_injective stratum_arrow
  rwa [Subtype.range_val] at he

theorem rank_ambient_edges (h : Fits n b m) (ht : 3*b-2*m ≤ 3) :
    inside (rankStratum n b m) = rankEdges b m := by
  by_cases hsmall : 3*b-2*m ≤ 1
  · rw [h.no_edges hsmall]
    simp [rankEdges,regularEdges,show 3*b-2*m ≠ 2 by omega,show 3*b-2*m ≠ 3 by omega,
      show ¬ 2 ≤ 3*b-2*m by omega]
  rw [joint_ambient]
  rcases h.2.1.eq_or_lt with rfl|hm
  · rw [← coverCount_congr (equalRankOrder h.2.2.1),regular_edges_small (by omega)]
    simp [rankEdges,show 3*b-2*b = b by omega]
  rcases (show 3*b-2*m = 2 ∨ 3*b-2*m = 3 by omega) with he|he
  · obtain ⟨e,_⟩ := h.four_diagram hm he
    rw [← coverCount_congr e,rankFour.covers,rankEdges,he,if_pos ⟨hm,le_rfl⟩]
    decide
  obtain ⟨e,_⟩ := h.seven_diagram hm he
  rw [← coverCount_congr e,rankSeven.covers,rankEdges,he,if_pos ⟨hm,by decide⟩]
  decide

end FiniteHilbert.Segre.Kronecker
