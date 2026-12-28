import FiniteHilbert.FlowMatrix
import FiniteHilbert.TerminalPowers
import FiniteHilbert.TerminalHomogeneous

/-!
# The action of a linear vector field on the last layer

Pull back the existing pure power spanning lemma to the polynomial ring.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

theorem forms_span {f : Poly (embDim H)} (hf : f ∈ Terminal.Forms H) :
    f ∈ Submodule.span ℂ (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) := by
  let L := (part (le_refl (lastDegree H))).comp (W H).subtype
  have he (x : Vec (embDim H)) : L (purePower H x) = linearForm x ^ lastDegree H := by
    change part (le_refl (lastDegree H)) (lin H x ^ lastDegree H) = _
    have hp : (linearForm x ^ lastDegree H).IsHomogeneous (lastDegree H) := by
      simpa only [one_mul] using (linearForm_homogeneous x).pow (lastDegree H)
    rw [← linearForm_proj,← map_pow,part_proj,homogeneousComponent_of_mem hp,if_pos rfl]
  have hm : f ∈ Submodule.map L (Submodule.span ℂ (Set.range (purePower H))) := by
    refine ⟨homogeneousEquiv H ⟨f,hf⟩,by rw [power_span]; trivial,?_⟩
    change part (le_refl (lastDegree H)) (proj H f) = _
    rw [part_proj,homogeneousComponent_of_mem hf,if_pos rfl]
  rw [Submodule.map_span,← Set.range_comp,show L ∘ purePower H = _ from funext he] at hm
  exact hm

theorem field_linear {n : ℕ} (T : Square n) (x : Vec n) :
    fieldMap n T (linearForm x) = ∑ i, x i • linearForm (T i) := by
  unfold linearForm
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Derivation.map_smul,field_X]; rfl

theorem field_form (hd : 2 ≤ lastDegree H) (T : Square (embDim H)) {f : Poly (embDim H)}
    (hf : f ∈ Terminal.Forms H) : fieldMap _ T f ∈ Terminal.Forms H := by
  have hs : Submodule.span ℂ (Set.range fun x : Vec (embDim H) ↦ linearForm x ^ lastDegree H) ≤
      (Terminal.Forms H).comap (fieldMap _ T).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change fieldMap _ T (linearForm x ^ lastDegree H) ∈ Terminal.Forms H
    rw [Derivation.leibniz_pow,smul_eq_mul,field_linear]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    apply Submodule.smul_mem
    have he : (∑ i, x i • linearForm (T i)).IsHomogeneous 1 :=
      (homogeneousSubmodule (Fin (embDim H)) ℂ 1).sum_mem
        fun i _ ↦ Submodule.smul_mem _ _ (linearForm_homogeneous _)
    have h := ((linearForm_homogeneous x).pow (lastDegree H-1)).mul he
    rw [one_mul,Nat.sub_add_cancel (by omega : 1 ≤ lastDegree H)] at h
    exact h
  exact hs (forms_span hf)

end FiniteHilbert.Terminal.Flow
