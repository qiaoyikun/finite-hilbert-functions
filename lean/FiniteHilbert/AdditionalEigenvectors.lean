import FiniteHilbert.FullResidualFactor
import FiniteHilbert.EigenvectorsInFlag

/-! Additional determinant roots have eigenvectors in the kernel of the residual factor. -/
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

theorem FactorsOn.flag (he : FactorsOn B H q) :
    let J := (ker q).map I.subtype
    J ≤ I ∧ finrank ℂ J = finrank ℂ (ker q) ∧
      ∀ x ∈ I, ∀ y ∈ J, tensor B x y = 0 := by
  refine ⟨?_,(Submodule.equivMapOfInjective I.subtype I.subtype_injective (ker q)).finrank_eq.symm,?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact v.property
  rintro x hx _ ⟨v,hv,rfl⟩
  change q v = 0 at hv
  exact (he ⟨x,hx⟩ v).trans (by rw [hv,map_zero])

theorem FactorsOn.away (he : FactorsOn B H q) (h : Regular (tensor B) first)
    (hr : Records (op h) N) (hm : m = r+2*d) (hi : m ≤ finrank ℂ I + d)
    (ht : t ∈ rootsOf N) (hh : Regular (tensor H) (atSlope t)) :
    ∃ v : (ker q).map I.subtype, (op h).HasEigenvector t v.val := by
  obtain ⟨_,hq,hk,hd⟩ := he.full h hm hi
  obtain ⟨hj,hdj,ho⟩ := he.flag
  obtain ⟨v,hv⟩ := eigenvector_inside h hr ho hj (by rw [hdj,hk,hd]; simp [Vec]) ht
  refine ⟨⟨v.val,v,?_,rfl⟩,hv⟩
  have hv' := hv.1
  rw [End.mem_eigenspace_iff,← sub_eq_zero,← Operator.shift_apply,← ratio_at] at hv'
  rw [ratio,LinearMap.comp_apply,LinearEquiv.coe_coe] at hv'
  have hz : member (tensor B) (atSlope t) v.val = 0 :=
    h.pairing.symm.injective (hv'.trans (map_zero _).symm)
  change q v = 0
  apply hh.1
  rw [map_zero,member_zero]
  intro y
  obtain ⟨w,rfl⟩ := hq y
  rw [← he v w]
  exact (member_zero _).mp hz _

end FiniteHilbert.Segre.Kronecker
