import FiniteHilbert.FullRowSupport
import FiniteHilbert.IndependentCoordinates

/-! Construct a singular frame at fixed slopes with independent kernels. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

theorem RowRelation.frame (h : RowRelation B t d ξ z) (ht : Function.Injective t)
    (hd : ∀ i, d ≠ t i) (hf : FreeRows B t) :
    ∃ β, Frame B t d ξ z β := by
  let b (i) := member (tensor B) first (ξ i)
  have hi := hf.independent h.row (h.support ht hd hf)
  refine ⟨LinearMap.pi b,ht,hd,h.nonzero,coordinates_surjective hi,?_,?_⟩
  · intro i y
    exact ray_of_zero (DFunLike.congr_fun (h.row i) y)
  intro y
  have hz := h.relation
  rw [map_add,map_sum,add_eq_zero_iff_neg_eq] at hz
  have he : tensor B z y 0 = -(∑ i, b i y) := by
    have h' := DFunLike.congr_fun hz.symm y
    rw [LinearMap.neg_apply,LinearMap.sum_apply] at h'
    exact h'
  have hy : atSlope d (tensor B z y) = 0 := DFunLike.congr_fun h.last y
  rw [ray_of_zero hy,he]
  rfl

theorem minimal_frame (hs : SingularPencil.Singular B) :
    ∃ (k : ℕ) (ξ : Fin k → Vec n) (z : Vec n) (β : Vec n →ₗ[ℂ] Vec k),
      Frame B (nodes k) k ξ z β ∧ FreeRows B (nodes k) := by
  obtain ⟨k,ξ,z,hf,h⟩ := first_relation hs
  obtain ⟨β,hβ⟩ := h.frame (nodes_injective k) nodes_spare hf
  exact ⟨k,ξ,z,β,hβ,hf⟩

end FiniteHilbert.Segre.Compression
