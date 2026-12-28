import FiniteHilbert.LocalCoverSeparation
import FiniteHilbert.StrictSpecialization
import FiniteHilbert.AdjacentRootCount

/-! Descent and reflection of fixed-label covers for comparable representatives. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
variable {F : (ℕ → ℕ) → ℕ}
variable {R : Blocks ℂ} {q p : ℕ} {w : Classes [1,n,2]}

theorem fixed_cover (hx : Represents L x) (hy : Represents M y)
    (hc : ProfileCover L M) : y ⋖ x := by
  have he := hx.properties.2.trans hy.properties.2.symm
  have hS := same_support hx.properties.1.1 hy.properties.1.1 he hc.1
  obtain ⟨a,q,p,hd⟩ := hc.move hx.properties.1.1 hy.properties.1.1 he
  have hn : ¬L.Perm M := fun hp ↦ hc.2.1 (fun t j ↦ le_of_eq (hp.symm.map _).sum_eq)
  refine ⟨dominance_lt hx hy hc.1 hn,?_⟩
  intro z hz hz'
  obtain ⟨T,_,ht⟩ := interval_record hy hz.le
  have h₁ := strict_segment hc hd hx hy hx ht le_rfl hz' hz.le
  have h₂ := strict_segment hc hd hx hy ht hy hz'.le hz le_rfl
  have h₃ := move_sum hd hS (past (profile L a))
  have h₄ : past (profile L a) (profile M a) ≤ 1 := by unfold past; split <;> decide
  omega

theorem fixed_iff (hx : Represents L x) (hy : Represents M y)
    (hd : Dominates L M) : y ⋖ x ↔ ProfileCover L M := by
  refine ⟨fun h ↦ ⟨hd,fun he ↦ h.1.not_ge (dominance_le hy hx he),?_⟩,fixed_cover hx hy⟩
  intro N hv hs h₁ h₂
  have he := hs.trans hx.properties.2
  have ha : Admissible N := by
    refine ⟨hv,fun t ↦ ?_⟩
    rw [he.trans hy.properties.2.symm]
    exact (h₂ t 1).trans_lt (hy.properties.1.2 t)
  obtain ⟨z,hz⟩ := (admissible_iff he).mp ha
  rcases h.eq_or_eq (dominance_le hz hy h₂) (dominance_le hx hz h₁) with h | h
  · have hp := (dominant_eq_iff hz hy h₂).mp h
    exact .inr (fun _ _ ↦ le_of_eq (hp.symm.map _).sum_eq)
  have hp := (dominant_eq_iff hx hz h₁).mp h.symm
  exact .inl (fun _ _ ↦ le_of_eq (hp.symm.map _).sum_eq)

end FiniteHilbert.Segre.Collision
