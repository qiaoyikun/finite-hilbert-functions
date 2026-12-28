import FiniteHilbert.CyclicKeyList
import FiniteHilbert.TwoRootNeighbors
import FiniteHilbert.PartitionCollision

/-! Each lower list consists of exactly the target keys for actual algebra covers. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {m n r : ℕ} {l k l' k' : List ℕ} {S T : NonColumn n}
  {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {z w : RegKey}
variable {x y : Classes [1,n,2]}

theorem lower_single : z ∈ lowerKeys n (singleKey S) ↔
    ∃ T, oneNode T ⋖ oneNode S ∧ z = singleKey T := by
  rw [singleKey,lowerKeys,mem_singles]
  constructor
  · rintro ⟨k,h,hk,rfl⟩
    obtain ⟨Q,he,rfl⟩ := mem_children.mp h
    exact ⟨⟨Q,(name_short Q).mp hk⟩,(one_arrow _ _).mpr he,rfl⟩
  rintro ⟨T,h,rfl⟩
  exact ⟨_,child_iff.mpr ((one_arrow S T).mp h),(name_short _).mpr T.property,rfl⟩

theorem lower_duo (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    z ∈ lowerKeys n (duoKey P Q) ↔
    (∃ T, oneNode T ⋖ duoNode hm hr hs P Q ∧ z = singleKey T) ∨
    ∃ P' Q', duoNode hm hr hs P' Q' ⋖ duoNode hm hr hs P Q ∧ z = duoKey P' Q' := by
  rw [duoKey,lower_pair,mem_duoNeighbors hm hr hs]
  refine or_congr ?_ Iff.rfl
  simp only [combined_iff hm hr hs,exists_eq_left,singleKey,combined,descending_add]

theorem lower_datum (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) (a : Datum n m r) :
    z ∈ lowerKeys n (datumKey a) ↔
    ∃ b, datumNode hm hr hs b ⋖ datumNode hm hr hs a ∧ z = datumKey b := by
  rcases a with S|⟨P,Q⟩
  · rw [datumKey,lower_single]
    constructor
    · rintro ⟨T,h,rfl⟩
      exact ⟨.inl T,h,rfl⟩
    rintro ⟨T|⟨P,Q⟩,h,rfl⟩
    · exact ⟨T,h,rfl⟩
    exact (no_return hm hr hs P Q S h.le).elim
  rw [datumKey,lower_duo hm hr hs]
  constructor
  · rintro (⟨T,h,rfl⟩|⟨P',Q',h,rfl⟩)
    · exact ⟨.inl T,h,rfl⟩
    exact ⟨.inr (P',Q'),h,rfl⟩
  rintro ⟨T|⟨P',Q'⟩,h,rfl⟩
  · exact .inl ⟨T,h,rfl⟩
  exact .inr ⟨P',Q',h,rfl⟩

end FiniteHilbert.Segre.Collision
