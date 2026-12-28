import FiniteHilbert.OrderedCoverDescent
import FiniteHilbert.CollisionCoverCriterion

/-! Testing an algebra cover after an injective alignment of labels. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
variable {F : (ℕ → ℕ) → ℕ}
variable {R : Blocks ℂ} {q p : ℕ} {w : Classes [1,n,2]}

theorem block_iff (hx : Represents L x) (hy : Represents M y) (hd : Dominates L M) :
    y ⋖ x ↔ BlockCover L M :=
  (fixed_iff hx hy hd).trans (block_cover_iff hx.properties.1.1 hy.properties.1.1
    (hx.properties.2.trans hy.properties.2.symm))

theorem Ranked.cover_of_inj (hr : Ranked rows) (hx : Represents rows.flatten x)
    (hy : Represents M y) (hf : Allowed rows.flatten f)
    (hi : Set.InjOn f (rootsOf rows.flatten)) (hb : BlockCover (joined rows f) M) :
    y ⋖ x := by
  have hz := hr.inj_rep (List.Perm.refl _) hx hf hi
  exact fixed_cover hz hy ((block_cover_iff hz.properties.1.1 hy.properties.1.1
    (hz.properties.2.trans hy.properties.2.symm)).mpr hb)

theorem Ranked.stable_iff (hr : Ranked rows) (hx : Represents rows.flatten x)
    (hy : Represents M y) (hc : (rootsOf rows.flatten).card = (rootsOf M).card) :
    y ⋖ x ↔ ∃ f, Allowed rows.flatten f ∧ Set.InjOn f (rootsOf rows.flatten) ∧
      BlockCover (joined rows f) M := by
  constructor
  · intro h
    obtain ⟨f,hf,hd⟩ := (hr.regular_iff (List.Perm.refl _) hx hy).mp h.1.le
    have he := hr.support (List.Perm.refl _) hy.properties.1.1
      (hx.properties.2.trans hy.properties.2.symm) hd
    have hi := Finset.card_image_iff.mp ((congrArg Finset.card he).trans hc.symm)
    exact ⟨f,hf,hi,(block_iff (hr.inj_rep (List.Perm.refl _) hx hf hi) hy hd).mp h⟩
  rintro ⟨_,hf,hi,hb⟩
  exact hr.cover_of_inj hx hy hf hi hb

end FiniteHilbert.Segre.Collision
