import FiniteHilbert.TailEquality
import FiniteHilbert.CollisionSupport
import FiniteHilbert.SegreChart

/-! Root count and total residual length move in opposite directions. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem sorted_model (hx : Represents L x) : ∃ rows, Ranked rows ∧ Represents rows.flatten x := by
  obtain ⟨rows,hr,he⟩ := ranked_exists hx.properties.1.1
  exact ⟨rows,hr,perm_rep hx he⟩

theorem support_le (hx : Represents L x) (hy : Represents M y) (h : y ≤ x) :
    (rootsOf M).card ≤ (rootsOf L).card := by
  obtain ⟨R,hr,he⟩ := ranked_exists hx.properties.1.1
  obtain ⟨f,_,hd⟩ := (hr.regular_iff he hx hy).mp h
  rw [← hr.support he hy.properties.1.1 (hx.properties.2.trans hy.properties.2.symm) hd]
  exact Finset.card_image_le

theorem Ranked.tails_mono (hr : Ranked rows) (hs : Ranked other)
    (hx : Represents rows.flatten x) (hy : Represents other.flatten y) (h : y ≤ x) :
    tails rows ≤ tails other := by
  obtain ⟨f,_,hd⟩ := (hr.regular_iff (List.Perm.refl _) hx hy).mp h
  rw [← hr.merge_tails f]
  exact (hr.merge f).tails_le hs hd

theorem Ranked.pure (hr : Ranked rows) (hs : Ranked other)
    (hd : Dominates (joined rows f) other.flatten) (he : tails rows = tails other) :
    (joined rows f).Perm other.flatten :=
  (hr.merge f).tails_perm hs hd ((hr.merge_tails f).trans he)

end FiniteHilbert.Segre.Collision
