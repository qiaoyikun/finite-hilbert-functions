import FiniteHilbert.IdealToForm
import FiniteHilbert.TerminalProjections

/-!
# Extracting fixed relations from a word chart

The residual of each word, after subtracting its coordinates in the
quotient basis, is fixed. Select a basis from these residuals.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

open FiniteHilbert.Terminal

variable {p : Space H} {k : Subfield ℂ}

theorem truncAut_cancel (x : Trunc H) : truncAut σ.symm H (truncAut σ H x) = x := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [truncAut_mk,truncAut_mk]
  exact congrArg _ ((polyAut σ _).symm_apply_apply f)

def FixedRelations (k : Subfield ℂ) (p : Space H) :=
  ∃ B : Basis (Fin (finrank ℂ (plain p.J))) ℂ (plain p.J),
    ∀ τ, Fixes k ∅ τ → ∀ i, truncAut τ H (B i).val = (B i).val

theorem StableOver.basis (hp : StableOver k p) : FixedRelations k p := by
  obtain ⟨_,w,_,_,hq⟩ := word_chart (p := p) rfl
  let a : Entry (wordValue H ∘ w) := ⟨p,_,hq⟩
  let r : Trunc H →ₗ[ℂ] plain p.J := (residual a).codRestrict _ (residual_mem a)
  have hs : Function.Surjective r := fun x ↦ ⟨x.val,Subtype.ext (residual_fix a x.property)⟩
  have ht : Submodule.span ℂ (Set.range (r ∘ wordValue H)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,wordValue_span,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hs
  obtain ⟨j,B,hB⟩ := select_basis _ ht rfl
  refine ⟨B,fun τ hτ i ↦ ?_⟩
  rw [hB]
  change truncAut τ H (residual a (wordValue H (j i))) = residual a (wordValue H (j i))
  rw [residual_apply,map_sub,truncAut_word,section_apply,map_sum]
  apply congrArg (_ - ·)
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hq' : a.q (wordValue H (j i)) l ∈ k := hq.stable_iff.mp hp ⟨(j i,l),rfl⟩
  rw [truncAut_smul,hτ.1 _ hq',Function.comp_apply,truncAut_word]

theorem FixedRelations.stable (h : FixedRelations k p) : StableOver k p := by
  obtain ⟨B,hB⟩ := h
  have hm (τ) (hτ : Fixes k ∅ τ) (x : Trunc H) (hx : x ∈ p.J) : truncAut τ H x ∈ p.J := by
    let z : plain p.J := ⟨x,hx⟩
    have he : (∑ i, B.repr z i • (B i).val) = x := by
      simpa only [map_sum,map_smul,Submodule.subtype_apply] using
        congrArg (plain p.J).subtype (B.sum_repr z)
    rw [← he,map_sum]
    apply (plain p.J).sum_mem
    intro i _
    rw [truncAut_smul,hB τ hτ]
    exact (plain p.J).smul_mem _ (B i).property
  intro τ hτ
  apply (point_fixed_iff τ p).mpr
  intro x
  refine ⟨fun hx ↦ ?_,hm τ hτ x⟩
  simpa only [truncAut_cancel] using hm τ.symm hτ.symm _ hx

theorem stable_iff_fixed_relations : StableOver k p ↔ FixedRelations k p :=
  ⟨StableOver.basis,FixedRelations.stable⟩

theorem form_iff_fixed_relations {a : Classes H} :
    Descent.HasForm k a ↔ ∃ p : Space H, classOf p = a ∧ FixedRelations k p := by
  simp only [form_iff_stable,stable_iff_fixed_relations]

end FiniteHilbert.Presentation
