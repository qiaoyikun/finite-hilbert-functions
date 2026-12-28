import FiniteHilbert.CyclicCoordinates
import FiniteHilbert.PolynomialCompression
import FiniteHilbert.FixedRestriction

/-! An actual input restriction for coprime cyclic records, with both outputs fixed. -/
noncomputable section
open HilbertModality Module LinearMap Filter Polynomial
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision Deformation
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {p q a b u v : ℂ[X]}

theorem compress_tensor (hp : p.Monic) (hq : q.Monic) (h : u*q+v*p = 1)
    (hd : q.natDegree < p.natDegree) (x y : AdjoinRoot q) :
    productPair hp q (embedShort p u hq x) (embedShort p u hq y) =
      productPair hq (-v) x y := by
  obtain ⟨h₀,h₁⟩ := compress_pair hp hq h hd x y
  rw [pair_eq,pair_eq,h₀,h₁]

theorem exact_compression (hA : SymSq.Fixed.Has A L) (hB : SymSq.Fixed.Has B M)
    (ht : Thin L) (hs : Thin M) (h : IsCoprime (poly L) (poly M)) (hd : m < n) :
    ∃ f : Vec m →ₗ[ℂ] Vec n, Function.Injective f ∧ B = pull A f LinearMap.id := by
  obtain ⟨u,v,he⟩ := h.symm
  have hw : IsUnit (AdjoinRoot.mk (poly L) (poly M)) :=
    isUnit_of_mul_eq_one _ _ ((mul_comm ..).trans (unit_of_bezout he))
  obtain ⟨e,he'⟩ := cyclic_coordinates hA ht hw
  obtain ⟨g,hg⟩ := cyclic_coordinates hB hs (weights_unit he).2
  let f := e.symm.toLinearMap.comp ((embedShort (poly L) u (poly_monic M)).comp g.toLinearMap)
  have hf (x y) : tensor B x y = tensor A (f x) (f y) := by
    rw [hg,he']
    simp only [f,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    exact (compress_tensor _ _ he (by rwa [poly_degree,poly_degree,hA.size_eq,hB.size_eq]) _ _).symm
  refine ⟨f,?_,hom_ext fun x y ↦ ?_⟩
  · intro x y e
    obtain ⟨hb,_⟩ := hB
    apply hb.1
    apply LinearMap.ext
    intro z
    rw [member_apply,member_apply,hf,hf,e]
  rw [← tensor_apply,← tensor_apply,tensor_pull,LinearMap.id_apply,hf]

end FiniteHilbert.Segre.Compression
