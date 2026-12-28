import FiniteHilbert.RegularKeyRows
import FiniteHilbert.RegularNodeEdges

/-! Read every comparison in the full algebra order from paths on the printed keys. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}

def keyPath (n : ℕ) (ks : List RegKey) :=
  Relation.ReflTransGen (fun z w ↦ (z,w) ∈ keyArrows n ks)

theorem KeyModel.path (D : KeyModel x ks) (a b : regularBelow x) :
    keyPath n ks (D.code a) (D.code b) ↔ b.val ≤ a.val := by
  haveI : Finite (regularBelow x) := (regular_finite x).to_subtype
  change _ ↔ b ≤ a
  rw [← reach_iff a b]
  constructor
  · have aux (z : RegKey) (hz : keyPath n ks (D.code a) z) :
        ∃ c, z = D.code c ∧ Relation.ReflTransGen Arrow a c := by
      induction hz with
      | refl => exact ⟨a,rfl,.refl⟩
      | tail _ h ih =>
        obtain ⟨c,rfl,hc⟩ := ih
        obtain ⟨s,t,he,es,rfl⟩ := D.steps.mp h
        obtain rfl := D.inj es
        exact ⟨t,rfl,hc.tail (below_cover.mpr he)⟩
    intro h
    obtain ⟨c,e,hc⟩ := aux _ h
    rwa [D.inj e]
  exact Relation.ReflTransGen.lift D.code (fun s t h ↦ (D.step s t).mpr (below_cover.mp h))

end FiniteHilbert.Segre.Collision
