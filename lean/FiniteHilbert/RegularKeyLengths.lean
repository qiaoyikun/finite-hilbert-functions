import FiniteHilbert.RegularKeyRows
import FiniteHilbert.DirectedCovers

/-! Relate the lengths of the two computed lists to the cardinalities on classes. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}

theorem KeyModel.vertices_length (D : KeyModel x ks) :
    ks.length = (regularBelow x).ncard := by
  rw [← List.toFinset_card_of_nodup D.distinct,← Set.ncard_coe_Finset]
  symm
  apply Set.ncard_congr (fun a h ↦ D.code ⟨a,h⟩)
  · exact fun a h ↦ List.mem_toFinset.mpr ((D.keys _).mpr ⟨⟨a,h⟩,rfl⟩)
  · exact fun _ _ _ _ e ↦ congrArg Subtype.val (D.inj e)
  intro z h
  obtain ⟨a,rfl⟩ := (D.keys _).mp (List.mem_toFinset.mp h)
  exact ⟨a,a.property,rfl⟩

theorem KeyModel.arrows_length (D : KeyModel x ks) :
    (keyArrows n ks).length = inside (regularBelow x) := by
  rw [← List.toFinset_card_of_nodup (keyArrows_nodup n D.distinct),
    ← Set.ncard_coe_Finset,inside]
  symm
  apply Set.ncard_congr (fun e h ↦ (D.code ⟨e.1,h.1⟩,D.code ⟨e.2,h.2.1⟩))
  · intro e h
    exact List.mem_toFinset.mpr ((D.step _ _).mpr h.2.2)
  · intro a b ha hb e
    exact Prod.ext (congrArg Subtype.val (D.inj (Prod.mk.inj e).1))
      (congrArg Subtype.val (D.inj (Prod.mk.inj e).2))
  rintro ⟨z,w⟩ h
  obtain ⟨a,b,he,rfl,rfl⟩ := D.steps.mp (List.mem_toFinset.mp h)
  exact ⟨(a,b),⟨a.property,b.property,he⟩,rfl⟩

def keySizes (n : ℕ) (ks : List RegKey) := (ks.length,(keyArrows n ks).length)

theorem KeyModel.lengths (D : KeyModel x ks) :
    keySizes n ks = ((regularBelow x).ncard,inside (regularBelow x)) :=
  Prod.ext D.vertices_length D.arrows_length

end FiniteHilbert.Segre.Collision
