import FiniteHilbert.FormDegrees
import FiniteHilbert.ClassConjugates
import FiniteHilbert.IntermediateDegrees

/-! Extension degrees before and after adjoining the field of moduli. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Descent
open Parameters
open scoped Classical

variable {H : HF} {a : Classes H} {k : Subfield ℂ} {n : ℕ}

open IntermediateField

theorem degrees_up {F E : IntermediateField k ℂ} (hle : F ≤ E)
    (hE : FiniteDimensional k E) (ha : HasForm E a) :
    FiniteDimensional k F ∧ ∃ m ∈ formDegrees F.toSubfield a,
      Module.finrank k F * m = Module.finrank k E := by
  obtain ⟨hF,hP⟩ := (tower_finite hle).mp hE
  exact ⟨hF,_,⟨extendScalars hle,hP,rfl,ha⟩,tower_degree hle⟩

theorem degrees_down {F : IntermediateField k ℂ} (hF : FiniteDimensional k F)
    (hn : n ∈ formDegrees F.toSubfield a) :
    Module.finrank k F * n ∈ formDegrees k a := by
  obtain ⟨E,hE,rfl,ha⟩ := hn
  let P := IntermediateField.restrictScalars k (show IntermediateField F ℂ from E)
  have hle : F ≤ P := fun z hz ↦ E.algebraMap_mem ⟨z,hz⟩
  exact ⟨P,(tower_finite hle).mpr ⟨hF,hE⟩,(tower_degree hle).symm,ha⟩

theorem through_moduli (hn : n ∈ formDegrees k a) :
    FiniteDimensional k (moduliExtension k a) ∧ ∃ m ∈ formDegrees (moduliField k a) a,
      Module.finrank k (moduliExtension k a) * m = n := by
  obtain ⟨E,hE,rfl,h⟩ := hn
  have hb : k ≤ E.toSubfield := fun z hz ↦ E.algebraMap_mem ⟨z,hz⟩
  exact degrees_up (F := moduliExtension k a) (moduliField_le_of_form hb h) hE h

theorem finite_of_degree (hn : n ∈ formDegrees k a) : (classOrbit k a).Finite := by
  have hf := (through_moduli hn).1
  have hc : (conjugates k (code a)).Finite := conjugates_finite_iff.mpr hf
  rw [← code_classOrbit] at hc
  exact hc.of_finite_image code_injective.injOn

theorem no_finite_form (h : (classOrbit k a).Infinite) : formDegrees k a = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hn ↦ h (finite_of_degree hn)

theorem scale_degrees (h : (classOrbit k a).Finite) :
    formDegrees k a = (fun m ↦ (classOrbit k a).ncard * m) '' formDegrees (moduliField k a) a := by
  obtain ⟨hf,he⟩ := classOrbit_degree h
  rw [← he]
  apply Set.Subset.antisymm
  · exact fun _ hn ↦ (through_moduli hn).2
  rintro _ ⟨m,hm,rfl⟩
  exact degrees_down hf hm

end FiniteHilbert.Descent
