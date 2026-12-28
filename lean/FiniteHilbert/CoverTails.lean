import FiniteHilbert.PureCollisionCovers

/-! Any regular cover losing labels is already a pure collision. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem Ranked.between (hr : Ranked rows) (hx : Represents rows.flatten x)
    (hy : Represents M y) (hf : Allowed rows.flatten f)
    (hd : Dominates (joined rows f) M) :
    ∃ z, Represents (joined rows f) z ∧ y ≤ z ∧ z ≤ x := by
  have hs := (hr.joined_size f).trans hx.properties.2
  have ha : Admissible (joined rows f) := by
    refine ⟨hr.joined_valid f,fun t ↦ ?_⟩
    rw [hs.trans hy.properties.2.symm]
    exact (hd t 1).trans_lt (hy.properties.1.2 t)
  obtain ⟨z,hz⟩ := (admissible_iff hs).mp ha
  exact ⟨z,hz,dominance_le hz hy hd,(hr.regular_iff (List.Perm.refl _) hx hz).mpr
    ⟨f,hf,fun _ _ ↦ le_rfl⟩⟩

theorem Ranked.covBy_tails (hr : Ranked rows) (hs : Ranked other)
    (hx : Represents rows.flatten x) (hy : Represents other.flatten y)
    (h : y ⋖ x) (hc : (rootsOf other.flatten).card < (rootsOf rows.flatten).card) :
    tails rows = tails other := by
  obtain ⟨f,hf,hd⟩ := (hr.regular_iff (List.Perm.refl _) hx hy).mp h.1.le
  obtain ⟨z,hz,h₁,h₂⟩ := hr.between hx hy hf hd
  have he : rootsOf (joined rows f) = rootsOf other.flatten := (hr.merge_support f).trans
    (hr.support (List.Perm.refl _) hy.properties.1.1 (hx.properties.2.trans hy.properties.2.symm) hd)
  have ht := support_strict hx hz h₂ (by rwa [he])
  have heq := (h.eq_or_eq h₁ h₂).resolve_right ht.ne
  apply le_antisymm (hr.tails_mono hs hx hy h.1.le)
  rw [← hr.merge_tails f]
  exact hs.tails_mono (hr.merge f) hy hz heq.le

end FiniteHilbert.Segre.Collision
