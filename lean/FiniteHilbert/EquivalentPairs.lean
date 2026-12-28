import FiniteHilbert.MatchDecompositions
import FiniteHilbert.IndependentMembers

/-! Output equivalence preserves rank and regularity on arbitrary pairs. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}

theorem Equivalent.refl (F : PairMap U) : Equivalent F F :=
  ⟨LinearEquiv.refl ℂ _,Congruent.refl F⟩

theorem Equivalent.symm (h : Equivalent F G) : Equivalent G F := by
  obtain ⟨w,e,he⟩ := h
  refine ⟨w.symm,e.symm,fun x y ↦ ?_⟩
  apply w.injective
  rw [outputs_apply,w.apply_symm_apply,← outputs_apply,he,e.apply_symm_apply,e.apply_symm_apply]

theorem Equivalent.trans (h : Equivalent F G) (g : Equivalent G D) : Equivalent F D := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨v,hv⟩ := g
  exact ⟨w.trans v,(hw.outputs_eq v).trans hv⟩

theorem Equivalent.change (w : Vec 2 ≃ₗ[ℂ] Vec 2) (A : Projection n 2) :
    Equivalent (tensor A) (tensor (Kronecker.change w A)) :=
  ⟨w,Congruent.refl _⟩

theorem Equivalent.size (h : Equivalent (tensor A) (tensor B)) : n = m := by
  obtain ⟨_,e,_⟩ := h
  simpa only [Vec,finrank_pi,Fintype.card_fin] using e.finrank_eq

theorem Equivalent.independent (h : Equivalent (tensor A) (tensor B))
    (ha : Function.Surjective A) : Function.Surjective B := by
  have hn := h.size
  obtain ⟨w,hw⟩ := h
  refine surjective_iff.mpr fun l hl ↦ ?_
  rw [← hw.nullity_eq,output_nullity,← hn]
  exact surjective_iff.mp ha _ ((map_ne_zero_iff w.dualMap w.dualMap.injective).mpr hl)

theorem Equivalent.regular (h : Equivalent (tensor A) (tensor B))
    (ha : ¬ SingularPencil.Singular A) : ¬ SingularPencil.Singular B := by
  obtain ⟨w,hw⟩ := h
  intro hb
  refine change_regular w ha (singular_iff_nullity.mpr fun l hl ↦ ?_)
  rw [tensor_change,hw.nullity_eq]
  exact singular_iff_nullity.mp hb _ hl

end FiniteHilbert.Segre.Kronecker
