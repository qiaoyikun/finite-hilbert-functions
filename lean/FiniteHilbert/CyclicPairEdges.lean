import FiniteHilbert.OneRootEdgeCount
import FiniteHilbert.LayerEdgeCount
import FiniteHilbert.PartitionCollision
import FiniteHilbert.CyclicPairCount

/-! Add the two partition layers and their pure collision arrows. -/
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

theorem duo_card (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    (Set.range (Function.uncurry (duoNode hm hr hs))).ncard = pairCount m r := by
  rw [pairCount]
  split
  · subst r; exact duo_count_eq hm hs
  exact duo_count_ne hm hr hs ‹m ≠ r›

theorem one_target (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) :
    ∃! y, y ∈ Set.range oneNode ∧ y ⋖ duoNode hm hr hs P Q := by
  refine ⟨_,⟨⟨_,rfl⟩,combined_arrow hm hr hs P Q⟩,?_⟩
  rintro _ ⟨⟨S,rfl⟩,h⟩
  exact congrArg oneNode ((combined_iff hm hr hs P Q S).mp h)

theorem cyclic_edges (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    inside (regularBelow (cyclicPair hm (by omega : m < n))) =
      partEdges n - 1 + pairEdges m r + pairCount m r := by
  have ht := one_edges (show 2 ≤ n by omega)
  rw [pair_range hm hr hs,layer_count (Set.finite_range _) (Set.finite_range _)
    (pair_disjoint hm hr hs),duo_card,duo_edges,← ht,Nat.add_sub_cancel]
  · rintro _ ⟨S,rfl⟩ _ ⟨⟨P,Q⟩,rfl⟩ h
    exact no_return hm hr hs P Q S h.le
  rintro _ ⟨⟨P,Q⟩,rfl⟩
  exact one_target hm hr hs P Q

end FiniteHilbert.Segre.Collision
