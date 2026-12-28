import FiniteHilbert.OrthogonalDimensionBound
import FiniteHilbert.KroneckerSum

/-! Bound the kernel of a residual factor using the nondegenerate ambient pairing. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}
variable {q : I →ₗ[ℂ] Vec r} {D : Blocks ℂ} {d : ℕ}

def FactorsOn (B : Projection m 2) (H : Projection r 2) {I : Submodule ℂ (Vec m)}
    (q : I →ₗ[ℂ] Vec r) :=
  ∀ x y : I, tensor B x.val y.val = tensor H (q x) (q y)

theorem FactorsOn.kernel {l : Dual ℂ (Vec 2)} (he : FactorsOn B H q) (hb : Regular (tensor B) l) :
    finrank ℂ (ker ((member (tensor H) l).comp q)) + finrank ℂ I ≤ m := by
  let K := ker ((member (tensor H) l).comp q)
  let J := K.map I.subtype
  have ho : ∀ x ∈ J, ∀ y ∈ I, member (tensor B) l x y = 0 := by
    rintro _ ⟨x,hx,rfl⟩ y hy
    change l (tensor B x.val y) = 0
    change member (tensor H) l (q x) = 0 at hx
    rw [he x ⟨y,hy⟩]
    exact LinearMap.congr_fun hx _
  have hi : Function.Injective ((member (tensor B) l).domRestrict J) :=
    hb.1.comp J.subtype_injective
  have hd := orthogonal_dimension ho hi
  change finrank ℂ K + _ ≤ _
  rw [(Submodule.equivMapOfInjective I.subtype I.subtype_injective K).finrank_eq]
  exact hd.trans (by simp [Vec])

end FiniteHilbert.Segre.Kronecker
