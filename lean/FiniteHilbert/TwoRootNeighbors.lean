import FiniteHilbert.RegularNeighbors
import FiniteHilbert.TwoRootArrows

/-! Products of dominance covers descend to unordered pair keys. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {m n r : ℕ} {l k l' k' : List ℕ} {S T : NonColumn n}
  {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {z w : RegKey}
variable {x y : Classes [1,n,2]}
open scoped PartitionOrder

theorem mem_nextPairs : z ∈ nextPairs (descending P) (descending Q) ↔
    ∃ (P' : Nat.Partition m) (Q' : Nat.Partition r), (P',Q') ⋖ (P,Q) ∧ z = duoKey P' Q' := by
  simp only [nextPairs,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨l,h,rfl⟩|⟨k,h,rfl⟩)
    · obtain ⟨P',he,rfl⟩ := mem_children.mp h
      exact ⟨P',Q,Prod.covBy_iff.mpr (.inl ⟨he,rfl⟩),rfl⟩
    obtain ⟨Q',he,rfl⟩ := mem_children.mp h
    exact ⟨P,Q',Prod.covBy_iff.mpr (.inr ⟨he,rfl⟩),rfl⟩
  rintro ⟨P',Q',h,rfl⟩
  rcases Prod.covBy_iff.mp h with ⟨he,hq⟩|⟨he,hp⟩
  · change Q' = Q at hq
    subst Q'
    exact .inl ⟨_,child_iff.mpr (show partitionEdge P P' from he),rfl⟩
  change P' = P at hp
  subst P'
  exact .inr ⟨_,child_iff.mpr (show partitionEdge Q Q' from he),rfl⟩

theorem mem_duoNeighbors (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    z ∈ nextPairs (descending P) (descending Q) ↔
    ∃ P' Q', duoNode hm hr hs P' Q' ⋖ duoNode hm hr hs P Q ∧ z = duoKey P' Q' := by
  rw [mem_nextPairs]
  constructor
  · rintro ⟨P',Q',h,rfl⟩
    exact ⟨P',Q',product_arrow hm hr hs h,rfl⟩
  rintro ⟨P',Q',h,rfl⟩
  by_cases e : m = r
  · subst r
    rcases (unordered_arrow hm hs _ _ _ _).mp h with h|h
    · exact ⟨P',Q',h,rfl⟩
    exact ⟨Q',P',h,pairKey_comm _ _⟩
  exact ⟨P',Q',(ordered_arrow hm hr hs e).mp h,rfl⟩

end FiniteHilbert.Segre.Collision
