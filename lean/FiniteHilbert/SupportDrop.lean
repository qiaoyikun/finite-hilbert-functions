import FiniteHilbert.StableSupport

/-! The target of a proper collision has at most two distinct roots. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem roots_nonempty (hx : Represents L x) : (rootsOf L).Nonempty := by
  have hn := (admissible_size hx.properties.1).trans hx.properties.2.le
  obtain ⟨u,hu⟩ := hx.roots
  exact ⟨_,tuple_support hu ⟨0,by omega⟩⟩

theorem Allowed.small_image (hx : Represents L x) (hf : Allowed L f)
    (hi : ¬Set.InjOn f (rootsOf L)) : ((rootsOf L).image f).card ≤ 2 := by
  rcases hf with ⟨a,b,c,d,hd,hp,rfl⟩ | ⟨a,b,c,rfl⟩
  · exfalso
    apply hi
    obtain ⟨u,hu⟩ := hx.roots
    have hn := (admissible_size hx.properties.1).trans hx.properties.2.le
    obtain ⟨ι,hι⟩ := positions (by omega) hx.properties.1.1 hu
    intro s hs t ht he
    apply hι.injOn (move_image hu hd hp) hs ht
    simpa only [Function.comp_apply,hι.at_root hs,hι.at_root ht] using he
  refine (Finset.card_le_card (t := {b,c}) ?_).trans ?_
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    unfold BinaryForms.exception
    split <;> simp
  exact (Finset.card_insert_le b {c}).trans (by simp)

theorem support_loss (hx : Represents L x) (hy : Represents M y) (h : y ≤ x)
    (hc : (rootsOf M).card < (rootsOf L).card) : (rootsOf M).card ≤ 2 := by
  obtain ⟨R,hr,he⟩ := ranked_exists hx.properties.1.1
  obtain ⟨f,hf,hd⟩ := (hr.regular_iff he hx hy).mp h
  have hs := hr.support he hy.properties.1.1 (hx.properties.2.trans hy.properties.2.symm) hd
  rw [← hs] at hc ⊢
  exact hf.small_image hx (fun hi ↦ hc.ne (Finset.card_image_iff.mpr hi))

end FiniteHilbert.Segre.Collision
