import FiniteHilbert.QuadraticClassClosure
import FiniteHilbert.ClosedDeterminantSupport

/-! Bound every regular compression by a closed condition in the class space. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}
variable {x y : Classes [1,n,2]}

def supportIdeal (n m k : ℕ) : Set (Classes [1,n,2]) :=
  {x | ∀ A : Projection n 2, law A ∈ orbit x → ∀ f : Vec m →ₗ[ℂ] Vec n,
    ∀ (h : Regular (tensor (pull A f LinearMap.id)) first) {N : Blocks ℂ},
      Records (op h) N → (rootsOf N).card ≤ k}

theorem support_closed (n k : ℕ) (hm : 2 ≤ m) : IsClosed (supportIdeal n m k) := by
  refine isClosed_of_closure_subset ?_
  intro y hy A ha f h N hr
  let p := restrictLaw f (LinearMap.id : End ℂ (Vec 2))
  have hs : Set.MapsTo p (coordinateLaws (supportIdeal n m k)) (supportLaws m k) := by
    rintro _ ⟨x,hx,B,hb,rfl⟩
    exact ⟨_,(restrict_eq B f _).symm,hx B hb f⟩
  have hb := map_closure p (restrict_poly _ _) hs ((coordinate_closure _ ha).mp hy)
  rw [show p (law A) = law (pull A f LinearMap.id) from restrict_eq _ _ _] at hb
  exact support_limit hm hb h hr

theorem support_lower (hm : 2 ≤ m) (hx : x ∈ supportIdeal n m k) (h : y ≤ x) :
    y ∈ supportIdeal n m k :=
  ((Moduli.specializes_iff x y).mpr h).mem_closed (support_closed n k hm) hx

end FiniteHilbert.Segre.Kronecker
