import FiniteHilbert.ExactTwoDiagram
import FiniteHilbert.ExactThreeDiagram

/-! All exact-rank diagrams inherit the ambient cover relation. -/
noncomputable section
open HilbertModality
open FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}

open Collision

theorem exact_arrow (x y : exactRank n b) : Arrow x.val y.val ↔ Arrow x y :=
  Moduli.locallyClosed_arrow (exact_locallyClosed normalRank (normal_closed n 2) b) x y

theorem exact_rank_arrow {d : ℕ} {D : SmallOrder d} (e : D.Vertex ≃o exactRank n b)
    (i j : Fin d) :
    Arrow (e (D.enum i)).val (e (D.enum j)).val ↔ j ∈ D.children i := by
  rw [exact_arrow,Arrow,apply_covBy_apply_iff]
  exact D.edge_iff _ _

def exactEdges (n b : ℕ) := regularEdges b + if b < n then 1 else 0

theorem exact_ambient_edges (hb : 2 ≤ b) (hn : b ≤ n) (hf : b ≤ 3) :
    inside (exactRank n b) = exactEdges n b := by
  have he := count_inside (Subtype.val : exactRank n b → Classes [1,n,2])
    Subtype.val_injective exact_arrow
  rw [Subtype.range_val] at he
  change _ = coverCount (exactRank n b) at he
  rw [he,exactEdges]
  rcases hn.eq_or_lt with rfl | h
  · rw [full_rank_set,← coverCount_congr (equalRankOrder le_rfl),regular_edges_small hf]
    simp
  rw [if_pos h]
  rcases (show b = 2 ∨ b = 3 by omega) with rfl|rfl
  · obtain ⟨e,_⟩ := exact_two_diagram h
    rw [← coverCount_congr e,rankThree.covers]
    decide
  obtain ⟨e,_⟩ := exact_three_diagram h
  rw [← coverCount_congr e,rankSix.covers]
  decide

end FiniteHilbert.Segre.Kronecker
