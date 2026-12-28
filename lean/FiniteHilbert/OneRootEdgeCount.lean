import FiniteHilbert.ColumnNeighbor
import FiniteHilbert.BottomEdgeCount
import FiniteHilbert.TwoRootEdgeCount

/-! Exactly one partition edge is lost when passing to admissible one-root pencils. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {rows other : List (Blocks ℂ)}
open Deformation
variable {S T : NonColumn n}
open scoped PartitionOrder

theorem subtype_count {A B : Type*} [PartialOrder A] [PartialOrder B] (s : Set A)
    (g : ↥s → B) (hi : Function.Injective g) (hc : ∀ u v, g v ⋖ g u ↔ v.val ⋖ u.val) :
    inside (Set.range g) = inside s := by
  symm
  refine Set.ncard_congr
    (fun e h ↦ (g ⟨e.1,h.1⟩,g ⟨e.2,h.2.1⟩)) (fun e h ↦
      ⟨⟨_,rfl⟩,⟨_,rfl⟩,(hc _ _).mpr h.2.2⟩) ?_ ?_
  · intro e d he hd h
    exact Prod.ext (congrArg Subtype.val (hi (congrArg Prod.fst h)))
      (congrArg Subtype.val (hi (congrArg Prod.snd h)))
  rintro ⟨a,b⟩ ⟨⟨x,(p : g x = a)⟩,⟨y,(q : g y = b)⟩,h⟩
  subst a b
  exact ⟨(x.val,y.val),⟨x.property,y.property,(hc x y).mp h⟩,rfl⟩

theorem one_edges (hn : 2 ≤ n) :
    inside (Set.range (oneNode (n := n))) + 1 = partEdges n := by
  rw [subtype_count {p | p ≠ columnPartition n} oneNode (one_injective n) one_arrow]
  exact count_delete_bottom column_le (column_edge hn)

theorem partEdges_pos (hn : 2 ≤ n) : 0 < partEdges n := by
  rw [← one_edges hn]
  exact Nat.succ_pos _

end FiniteHilbert.Segre.Collision
