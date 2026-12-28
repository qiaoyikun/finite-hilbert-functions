import FiniteHilbert.RankSizeFlag
import FiniteHilbert.EigenvectorsInFlag

/-! Bound determinant support in every regular compression of normal-rank size. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}

theorem compression_support (ha : Compression.Decomposition A L H)
    (hm : m + L.length = n) (h : Regular (tensor (pull A f LinearMap.id)) first)
    (hr : Records (op h) N) : (rootsOf N).card + L.sum ≤ m := by
  obtain ⟨I,J,hj,hl,hu,ho⟩ := rank_size_flag ha hm f
  have hd : finrank ℂ (Vec m) = m := by simp [Vec]
  have hb := support_in_flag h hr ho hj (by rw [hd]; omega)
  have hi : Function.Injective ((member (tensor (pull A f LinearMap.id)) first).domRestrict I) :=
    h.1.comp I.subtype_injective
  have ht := orthogonal_dimension
    (J := J) (fun x hx y hy ↦ by rw [member_apply,ho x hx y hy,map_zero]) hi
  omega

end FiniteHilbert.Segre.Kronecker
