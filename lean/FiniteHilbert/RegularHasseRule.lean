import FiniteHilbert.StableCoverCriterion
import FiniteHilbert.FixedLimitClasses

/-! All Hasse edges with regular endpoints, including the polar order. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

def RegularEdge (rows other : List (Blocks ℂ)) : Prop :=
  (∃ f, Allowed rows.flatten f ∧ Set.InjOn f (rootsOf rows.flatten) ∧
    BlockCover (joined rows f) other.flatten) ∨
  (RootStep (rootsOf rows.flatten).card (rootsOf other.flatten).card ∧
    ∃ f, Allowed rows.flatten f ∧ (joined rows f).Perm other.flatten)

theorem Ranked.cover_iff (hr : Ranked rows) (hs : Ranked other)
    (hx : Represents rows.flatten x) (hy : Represents other.flatten y) :
    y ⋖ x ↔ RegularEdge rows other := by
  constructor
  · intro h
    rcases (support_le hx hy h.1.le).eq_or_lt with he | he
    · exact .inl ((hr.stable_iff hx hy he.symm).mp h)
    exact .inr ((hr.pure_iff hs hx hy he).mp h)
  rintro (⟨_,hf,hi,hb⟩ | ⟨hc,hf⟩)
  · exact hr.cover_of_inj hx hy hf hi hb
  exact (hr.pure_iff hs hx hy (by unfold RootStep at hc; omega)).mpr ⟨hc,hf⟩

open SymSq in
theorem polar_cover {q : ℕ} {x' y' : Classes [1,n,q]}
    (px : DualPair x x') (py : DualPair y y') : y' ⋖ x' ↔ y ⋖ x := by
  have h : 0 < n ∧ 0 < q := by simpa [wellFormed] using (rep x').property.1
  let e := dualOrderIso h.1 (by decide : 0 < 2) h.2 px.sum
  have hx : x' = e x := px.unique (SymSq.dual_spec h.1 h.2 px.sum x)
  have hy : y' = e y := py.unique (SymSq.dual_spec h.1 h.2 px.sum y)
  rw [hx,hy,e.map_covBy]

theorem Ranked.polar_cover_iff {q : ℕ} {x' y' : Classes [1,n,q]}
    (hr : Ranked rows) (hs : Ranked other)
    (hx : Represents rows.flatten x) (hy : Represents other.flatten y)
    (px : SymSq.DualPair x x') (py : SymSq.DualPair y y') :
    y' ⋖ x' ↔ RegularEdge rows other :=
  (polar_cover px py).trans (hr.cover_iff hs hx hy)

end FiniteHilbert.Segre.Collision
