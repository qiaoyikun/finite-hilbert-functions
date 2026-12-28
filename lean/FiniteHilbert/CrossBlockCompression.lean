import FiniteHilbert.SingularBlockModel
import FiniteHilbert.AffineRestriction
import FiniteHilbert.SeparatedCompression

/-! Replace the cyclic block by an arbitrary residual pencil of disjoint spectrum. -/
noncomputable section
open HilbertModality Module LinearMap Filter Polynomial
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {p q a b u v : ℂ[X]}
variable {t : Vec k} {d : ℂ}
variable {α β : Vec m →ₗ[ℂ] Vec k} {γ : Dual ℂ (Vec m)} {w : Vec m →ₗ[ℂ] Vec r}

theorem cross_separated (ha : SymSq.Fixed.Has A L) (hL : Thin L) (hn : n = r + 2*k + 1)
    (ht : Function.Injective t) (hd : ∀ i, d ≠ t i) (hb : CrossBlock B t d α β γ)
    (hD : SymSq.Fixed.Has D M) (hs : ∀ s ∈ rootsOf L, s ∉ rootsOf M)
    (w : Vec m →ₗ[ℂ] Vec r) : Cut A (B + pull D w LinearMap.id) := by
  obtain ⟨u,v,h⟩ := (separated_poly hs).symm
  have hw : IsUnit (AdjoinRoot.mk (poly L) (poly M)) :=
    isUnit_of_mul_eq_one _ _ ((mul_comm ..).trans (unit_of_bezout h))
  obtain ⟨e,he⟩ := cyclic_coordinates ha hL hw
  have he' : A = display (poly_monic L) (poly M) e :=
    hom_ext fun x y ↦ (he x y).trans (display_eq _ _ _ x y).symm
  let g := coordinate (poly_monic M) ((poly_degree M).trans hD.size_eq)
  have hg := packed_display hD.valid (weights_unit h).2 g
  have hc := cut_iff.mpr (SymSq.Fixed.of_dominance hg hD (pack_dominates M))
  rw [he']
  exact cut_affine B (cross_model _ _ h (by rw [poly_degree,poly_degree,ha.size_eq,hD.size_eq,hn])
    ht hd hb e g) hc w

end FiniteHilbert.Segre.Compression
