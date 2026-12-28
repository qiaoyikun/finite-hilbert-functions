import FiniteHilbert.InjectiveCollision

/-! An equal count of distinct labels reduces the order to a fixed-label test. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem Ranked.inj_rep (hr : Ranked rows) (he : L.Perm rows.flatten)
    (hx : Represents L x) (hf : Allowed L f) (hi : Set.InjOn f (rootsOf L)) :
    Represents (joined rows f) x := by
  have hn := (admissible_size hx.properties.1).trans hx.properties.2.le
  obtain ⟨u,hu⟩ := hx.roots
  obtain ⟨ι,hι⟩ := positions (by omega) hx.properties.1.1 hu
  rw [← hι.joined he f]
  exact hr.rep_image he hx hι (hf.image_of_inj hi hu)

theorem Ranked.aligned (hr : Ranked rows) (he : L.Perm rows.flatten)
    (hx : Represents L x) (hy : Represents M y) (h : y ≤ x)
    (hc : (rootsOf L).card = (rootsOf M).card) :
    ∃ f, Set.InjOn f (rootsOf L) ∧ (rootsOf L).image f = rootsOf M ∧
      Represents (joined rows f) x ∧ Dominates (joined rows f) M := by
  obtain ⟨f,hf,hd⟩ := (hr.regular_iff he hx hy).mp h
  have hs := hr.support he hy.properties.1.1 (hx.properties.2.trans hy.properties.2.symm) hd
  have hi := Finset.card_image_iff.mp ((congrArg Finset.card hs).trans hc.symm)
  exact ⟨f,hi,hs,hr.inj_rep he hx hf hi,hd⟩

theorem Ranked.equal (hr : Ranked rows) (hs : Ranked other)
    (hx : Represents rows.flatten x) (hy : Represents other.flatten y) (h : y ≤ x)
    (hc : (rootsOf rows.flatten).card = (rootsOf other.flatten).card)
    (ht : tails rows = tails other) : x = y := by
  obtain ⟨_,_,_,hz,hd⟩ := hr.aligned (List.Perm.refl _) hx hy h hc
  exact (perm_rep hz (hr.pure hs hd ht)).unique hy

end FiniteHilbert.Segre.Collision
