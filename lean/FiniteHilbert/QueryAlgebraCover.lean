import FiniteHilbert.OrderedCoverClasses
import FiniteHilbert.FixedLocalCovers

/-! A witness to sharpness of each retained coordinate on an actual Hasse edge. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
open SymSq SymSq.Minors Congruence RegularPencil
variable {A B : Projection n 2}
open LocalTest
variable {D : Projection n 2} {S : Finset ℂ} {X : Σ _ : ℂ, ℕ}

theorem query_edge (hn : 3 ≤ n) (g : Regular (tensor D) first) (hd : Function.Surjective D)
    (mode : ℂ → Bool) (hs : ∀ t, t ∈ S ↔ determinant D (Minors.point t (-1)) = 0)
    (hx : X ∈ queries D S) :
    ∃ U V : Fiber D, Fixed.Jump U V mode S X ∧ Fixed.Covers U.pencil V.pencil ∧
      V.algebraClass ⋖ U.algebraClass := by
  obtain ⟨U,V,hj,hc,_⟩ := Fixed.query_cover hn g hd mode hs hx
  exact ⟨U,V,hj,hc,(chart_cover U.realized V.realized hc.1 V.regular).mp hc⟩

theorem query_polar_edge {q : ℕ} (hn : 3 ≤ n) (hq : 0 < q) (he : 2+q = monomialCount n 2)
    (g : Regular (tensor D) first) (hd : Function.Surjective D)
    (mode : ℂ → Bool) (hs : ∀ t, t ∈ S ↔ determinant D (Minors.point t (-1)) = 0)
    (hx : X ∈ queries D S) :
    ∃ (U V : Fiber D) (x' y' : Classes [1,n,q]), Fixed.Jump U V mode S X ∧
      Fixed.Covers U.pencil V.pencil ∧ V.algebraClass ⋖ U.algebraClass ∧
      DualPair U.algebraClass x' ∧ DualPair V.algebraClass y' ∧ y' ⋖ x' := by
  obtain ⟨U,V,hj,hc,h⟩ := query_edge hn g hd mode hs hx
  have hU := SymSq.dual_spec (by omega) hq he U.algebraClass
  have hV := SymSq.dual_spec (by omega) hq he V.algebraClass
  exact ⟨U,V,_,_,hj,hc,h,hU,hV,(polar_cover hU hV).mpr h⟩

end FiniteHilbert.Segre.Collision
