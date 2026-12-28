import FiniteHilbert.RelationFrame
import FiniteHilbert.PresentationField

/-!
# Descent of an ideal from fixed equations

If the coefficients of a frame for the terminal plane lie in a
subfield, so do all normalized word coordinates of the ideal.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}

theorem frame_span (b : Basis (Fin r) ℂ (relations a)) :
    Submodule.span ℂ (Set.range (frame b)) = relations a := by
  change Submodule.span ℂ (Set.range ((relations a).subtype ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]

theorem frame_fixed (h : Shape H r) (b : Basis (Fin r) ℂ (relations a)) (σ : ℂ ≃+* ℂ)
    (hb : ∀ i, polyAut σ _ (frame b i).val = (frame b i).val) : twistPoint σ a = a := by
  have hi : relations a ≤ relations (twistPoint σ a) := by
    rw [← frame_span b]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,relation_mem]
    have he : truncAut σ H (proj H (frame b i).val) = proj H (frame b i).val :=
      (truncAut_mk σ _).trans (congrArg (proj H) (hb i))
    rw [← he]
    exact (mem_transport σ _ _).mpr ((relation_mem a _).mp (b i).property)
  have he := Submodule.eq_of_le_of_finrank_le hi (by rw [relations_dim h,relations_dim h])
  apply h.plane_injective
  exact (Submodule.map_injective_of_injective
    (f := (homogeneousEquiv H).symm.toLinearMap) (homogeneousEquiv H).symm.injective) he.symm

theorem frame_defined (h : Shape H r) (b : Basis (Fin r) ℂ (relations a)) {K : Subfield ℂ}
    (hb : ∀ i, ∀ m : Fin (embDim H) →₀ ℕ, MvPolynomial.coeff m (frame b i).val ∈ K) :
    Set.range (coords (wordMap a)) ⊆ K := by
  apply stable_coordinates_iff.mp
  intro σ hσ
  apply frame_fixed h b
  intro i
  apply MvPolynomial.ext
  intro m
  exact (MvPolynomial.coeff_map σ.toRingHom (frame b i).val m).trans (hσ.1 _ (hb i m))

end FiniteHilbert.Terminal.Flow
