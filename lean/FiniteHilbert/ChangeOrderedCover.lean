import FiniteHilbert.OrderedCoverDescent
import FiniteHilbert.FixedHasseRule

/-! Change the output chart of an ordered cover and compare with the full class order. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
open SymSq SymSq.Minors Congruence RegularPencil
variable {A B : Projection n 2}

theorem covers_back (w : Vec 2 ≃ₗ[ℂ] Vec 2)
    (h : Fixed.Covers (pull A LinearMap.id w.toLinearMap)
      (pull B LinearMap.id w.toLinearMap)) : Fixed.Covers A B := by
  refine ⟨(Fixed.change_iff w).mp h.1,fun e ↦ h.2.1 (e.post w.toLinearMap),?_⟩
  intro C h₁ h₂
  rcases h.2.2 _ (h₁.post w.toLinearMap) (h₂.post w.toLinearMap) with h | h
  · exact .inl ((Fixed.change_iff w).mp h)
  exact .inr ((Fixed.change_iff w).mp h)

theorem covers_change (w : Vec 2 ≃ₗ[ℂ] Vec 2) :
    Fixed.Covers (pull A LinearMap.id w.toLinearMap) (pull B LinearMap.id w.toLinearMap) ↔
      Fixed.Covers A B := by
  refine ⟨covers_back w,fun h ↦ covers_back w.symm ?_⟩
  rw [Fixed.cancel_output,Fixed.cancel_output]
  exact h

theorem chart_cover (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (e : Fixed.Limit A B) (g : Regular (tensor B) first) : Fixed.Covers A B ↔ y ⋖ x := by
  have h := Fixed.regular_source g (e.inclusion n)
  obtain ⟨L,hl⟩ := Segre.record (op h)
  obtain ⟨M,hm⟩ := Segre.record (op g)
  have hx : Fixed.Has A L := ⟨h,hl⟩
  have hy : Fixed.Has B M := ⟨g,hm⟩
  exact (Fixed.covers_profile hx hy).trans (fixed_iff ⟨A,h,ha,hl⟩ ⟨B,g,hb,hm⟩
    ((Fixed.limit_iff_dominance hx hy).mp e)).symm

end FiniteHilbert.Segre.Collision
