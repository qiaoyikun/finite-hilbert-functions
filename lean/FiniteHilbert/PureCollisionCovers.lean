import FiniteHilbert.AdjacentRootCount

/-! A pure collision with no permitted intermediate support size is a cover. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem Ranked.collision_cover (hr : Ranked rows) (hs : Ranked other)
    (hx : Represents rows.flatten x) (hy : Represents other.flatten y) (h : y ≤ x)
    (hc : RootStep (rootsOf rows.flatten).card (rootsOf other.flatten).card)
    (ht : tails rows = tails other) : y ⋖ x := by
  refine covBy_iff_lt_and_eq_or_eq.mpr ⟨support_strict hx hy h ?_,fun z h₁ h₂ ↦ ?_⟩
  · unfold RootStep at hc
    omega
  obtain ⟨T,hT,hz⟩ := interval_record hy h₁
  have he : tails T = tails other :=
    le_antisymm (hT.tails_mono hs hz hy h₁) (ht ▸ hr.tails_mono hT hx hz h₂)
  rcases hc.interval hx hy hz h₁ h₂ with ha | ha
  · exact .inr (hr.equal hT hx hz h₂ ha.symm (ht.trans he.symm)).symm
  exact .inl (hT.equal hs hz hy h₁ ha he)

end FiniteHilbert.Segre.Collision
