import FiniteHilbert.ParameterRecovery
import FiniteHilbert.BoundedDescent

/-! Coordinates with the same stabilizer as a class determine its fields and parameter count. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {H : HF} {A : Classes H} {z : ℂ}

/-- The stabilizer of the class fixes exactly the same data as pointwise
fixation of the specified scalars. No simultaneous choice over all classes is needed. -/
def StabilizerCoordinates (A : Classes H) (B : Set ℂ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, twistOrder σ H A = A ↔ ∀ z ∈ B, σ z = z

namespace StabilizerCoordinates

variable {B : Set ℂ} (h : StabilizerCoordinates A B) (k : Subfield ℂ)
include h

theorem moduli :
    moduliField k A = (IntermediateField.adjoin k B).toSubfield := by
  ext x
  rw [mem_moduliField,← fixed_iff_mem]
  simp_rw [fixes_adjoin_iff,h _]
  exact ⟨fun hs σ hx ↦ hs σ (hx.mono (Set.empty_subset _)) hx.2,
    fun hs σ hx he ↦ hs σ ⟨hx.1,he⟩⟩

theorem field : classField k A = fieldOf k B := by
  rw [classField_moduliField,h.moduli,fieldOf_adjoin]

theorem rank (hb : B.Finite) : count k A = trSize k B :=
  count_of_coordinates hb (h.field k)

end StabilizerCoordinates

def ScalarInvariant (A : Classes H) (z : ℂ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, twistOrder σ H A = A ↔ σ z = z

variable (h : ScalarInvariant A z) (k : Subfield ℂ)
include h

theorem ScalarInvariant.singleton : StabilizerCoordinates A {z} := by
  intro σ
  simpa using h σ

theorem ScalarInvariant.mem : z ∈ moduliField k A :=
  mem_moduliField.mpr fun σ _ hA ↦ (h σ).mp hA

theorem ScalarInvariant.fixed :
    (∀ σ, Fixes k ∅ σ → twistOrder σ H A = A) ↔ z ∈ k := by
  simp_rw [h _]
  exact fixed_iff_mem

theorem ScalarInvariant.moduli :
    moduliField k A = (IntermediateField.adjoin k {z}).toSubfield :=
  h.singleton.moduli k

theorem ScalarInvariant.field : classField k A = fieldOf k {z} :=
  h.singleton.field k

theorem ScalarInvariant.rank : count k A = trSize k {z} :=
  h.singleton.rank k (Set.finite_singleton _)

theorem ScalarInvariant.algebraic : count k A = 0 ↔ IsAlgebraic k z := by
  rw [count_zero,form_iff_fixed,h.fixed,mem_algebraic_iff]

theorem ScalarInvariant.transcendental : count k A = 1 ↔ Transcendental k z := by
  refine ⟨fun he ha ↦ (show (0 : ℕ) ≠ 1 by decide)
    (((h.algebraic k).mpr ha).symm.trans he),fun hn ↦ ?_⟩
  rw [h.rank]
  simpa using trSize_insert_new k Set.finite_empty (mt (mem_algebraic_iff k).mp hn)

end FiniteHilbert.Parameters
