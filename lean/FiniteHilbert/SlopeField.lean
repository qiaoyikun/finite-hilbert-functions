import FiniteHilbert.SplitSpectrum

/-! Every normalized slope generates the least field over which a simple class splits. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}

open IntermediateField Module
variable {r z : ℂ} {σ : ℂ ≃+* ℂ} {E : IntermediateField k ℂ}

def slopeField (k : Subfield ℂ) (t : Parameter) : IntermediateField k ℂ :=
  adjoin k (fiber t)

theorem slope_le : slopeField k t ≤ E ↔ Split E.toSubfield t := by
  rw [slopeField,adjoin_le_iff,split_all]
  rfl

theorem slope_mem (k : Subfield ℂ) (h : x ∈ fiber t) : x ∈ slopeField k t :=
  subset_adjoin _ _ h

theorem single_slope (k : Subfield ℂ) (h : x ∈ fiber t) :
    adjoin k {x} = slopeField k t :=
  le_antisymm (adjoin_simple_le_iff.mpr (slope_mem k h))
    (slope_le.mpr (split_iff.mpr ⟨x,h,mem_adjoin_simple_self k x⟩))

theorem split_bot : Split k t ↔ slopeField k t = ⊥ := by
  have hb : (⊥ : IntermediateField k ℂ).toSubfield = k := by
    ext z
    rw [mem_toSubfield,mem_bot]
    exact ⟨fun ⟨x,h⟩ ↦ h ▸ x.property,fun h ↦ ⟨⟨z,h⟩,rfl⟩⟩
  rw [← le_bot_iff,slope_le,hb]

end FiniteHilbert.Segre.Four.Chart
