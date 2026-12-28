import FiniteHilbert.KernelInsideRestriction
import FiniteHilbert.SingularBlockTest

/-! Locate an eigenvector for every root inside the same subspace. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}

theorem eigenvector_inside (h : Regular (tensor B) first) (hr : Records (op h) N)
    (ho : ∀ x ∈ I, ∀ y ∈ J, tensor B x y = 0) (hj : J ≤ I)
    (hd : finrank ℂ (Vec m) ≤ finrank ℂ I + finrank ℂ J) (ht : t ∈ rootsOf N) :
    ∃ v : I, (op h).HasEigenvector t v.val := by
  have hk : ker (member (tensor B) (atSlope t)) ≠ ⊥ := by
    intro he
    have he' : nullity (tensor B) (atSlope t) = 0 := by rw [nullity,he,finrank_bot]
    exact (off_support ⟨h,hr⟩ t).mp (nullity_zero.mp he') ht
  obtain ⟨v,hv,hn,he⟩ := radical_inside
    (fun x y ↦ congrArg (atSlope t) (tensor_symm B x y))
    (fun x hx y hy ↦ by rw [member_apply,ho x hx y hy,map_zero]) hj hd hk
  refine ⟨⟨v,hv⟩,?_,hn⟩
  rw [End.mem_eigenspace_iff,← sub_eq_zero,← Operator.shift_apply,← ratio_at]
  rw [ratio,LinearMap.comp_apply,he,map_zero]

theorem support_in_flag (h : Regular (tensor B) first) (hr : Records (op h) N)
    (ho : ∀ x ∈ I, ∀ y ∈ J, tensor B x y = 0) (hj : J ≤ I)
    (hd : finrank ℂ (Vec m) ≤ finrank ℂ I + finrank ℂ J) :
    (rootsOf N).card ≤ finrank ℂ I := by
  choose v hv using fun i : ↥(rootsOf N) ↦ eigenvector_inside h hr ho hj hd i.property
  have hi : LinearIndependent ℂ v :=
    LinearIndependent.of_comp I.subtype ((op h).eigenvectors_linearIndependent'
      (fun i : ↥(rootsOf N) ↦ i.val) Subtype.val_injective _ hv)
  simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank

end FiniteHilbert.Segre.Kronecker
