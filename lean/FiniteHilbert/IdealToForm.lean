import FiniteHilbert.ConjugateChart
import FiniteHilbert.FormToIdeal
import FiniteHilbert.PointProjection
import FiniteHilbert.DefinitionFields
import HilbertModality.IdealGeometry

/-!
# Finite free descent is equivalent to a rational minimal presentation

The chosen word basis need not contain the empty word. Its coordinates
and those of each product lie in the ground field by invariance.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

variable {p : Space H} {a : Classes H} {k : Subfield ℂ}

theorem word_chart (ha : classOf p = a) :
    ∃ (π : Trunc H →ₐ[ℂ] a.out.val.carrier) (w : QuotIndex H → Word H)
      (B : Basis (QuotIndex H) ℂ a.out.val.carrier),
      (∀ i, B i = π (wordValue H (w i))) ∧
      Normalized p (wordValue H ∘ w) (B.equivFun.toLinearMap.comp π.toLinearMap) := by
  obtain ⟨π,hs,_,hp⟩ := projection_of_point ha
  have hu : Submodule.span ℂ (Set.range (π.toLinearMap ∘ wordValue H)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,wordValue_span,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hs
  obtain ⟨w,B,hB⟩ := select_basis _ hu a.out.property.finrank
  refine ⟨π,w,B,hB,?_,?_⟩
  · intro i
    change B.equivFun ((π.toLinearMap ∘ wordValue H) (w i)) = _
    rw [← hB]
    funext j
    by_cases h : i = j
    · subst j
      simp [Basis.equivFun_self,basisVector]
    simp [Basis.equivFun_self,basisVector,h,Pi.single_eq_of_ne (Ne.symm h)]
  intro x
  change B.equivFun (π x) = 0 ↔ _
  rw [map_eq_zero_iff _ B.equivFun.injective,hp]

theorem form_of_stable (ha : classOf p = a) (hp : StableOver k p) :
    Descent.HasForm k a := by
  obtain ⟨π,w,B,hB,h⟩ := word_chart ha
  have hr (z : Trunc H) (hz : ∀ τ, Fixes k ∅ τ → truncAut τ H z = z) (i : QuotIndex H) :
      B.repr (π z) i ∈ k := h.coordinate_mem hp hz i
  have hc : Descent.coefficients B ⊆ k := by
    rintro _ (⟨i,rfl⟩|⟨⟨i,j,l⟩,rfl⟩)
    · simpa only [map_one] using hr 1 (fun τ _ ↦ map_one _) i
    change B.repr (B i * B j) l ∈ k
    rw [hB,hB,← map_mul]
    exact hr _ (fun τ _ ↦ by rw [map_mul,truncAut_word,truncAut_word]) l
  obtain ⟨R,_,_,hC,e⟩ := Descent.descend_basis B k hc
  exact ⟨R,inferInstance,inferInstance,radicalDim H+1,hC,e⟩

theorem form_iff_stable :
    Descent.HasForm k a ↔ ∃ p : Space H, classOf p = a ∧ StableOver k p :=
  ⟨stable_of_form,fun ⟨_,ha,hp⟩ ↦ form_of_stable ha hp⟩

theorem form_iff_word_chart :
    Descent.HasForm k a ↔ ∃ (p : Space H) (w : QuotIndex H → Word H) (q : QuotMap H),
      classOf p = a ∧ Normalized p (wordValue H ∘ w) q ∧ Set.range (coords q) ⊆ k := by
  constructor
  · intro h
    obtain ⟨p,ha,hp⟩ := stable_of_form h
    obtain ⟨π,w,B,_,hn⟩ := word_chart ha
    exact ⟨p,w,_,ha,hn,hn.stable_iff.mp hp⟩
  rintro ⟨p,w,q,ha,hn,hq⟩
  exact form_of_stable ha (hn.stable_iff.mpr hq)

end FiniteHilbert.Presentation
