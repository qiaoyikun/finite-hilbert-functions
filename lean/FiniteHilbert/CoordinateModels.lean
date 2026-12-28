import FiniteHilbert.ScalarInvariant

/-! Invariant coordinates over a subfield, and actual models over a closed subfield. -/
open HilbertModality
namespace FiniteHilbert.Parameters

variable {H : HF} {A : Classes H} {B : Set ℂ}

theorem StabilizerCoordinates.fixed_iff (h : StabilizerCoordinates A B) (k : Subfield ℂ) :
    (∀ σ, Fixes k ∅ σ → twistOrder σ H A = A) ↔ B ⊆ (k : Set ℂ) := by
  constructor
  · intro ha z hz
    exact fixed_iff_mem.mp fun σ hσ ↦ (h σ).mp (ha σ hσ) z hz
  intro hb σ hσ
  exact (h σ).mpr fun z hz ↦ fixed_iff_mem.mpr (hb hz) σ hσ

theorem StabilizerCoordinates.form (h : StabilizerCoordinates A B)
    (k : Subfield ℂ) [IsAlgClosed k] :
    Descent.HasForm k A ↔ B ⊆ (k : Set ℂ) :=
  form_iff_fixed.trans (h.fixed_iff k)

theorem StabilizerCoordinates.algebraic_iff (h : StabilizerCoordinates A B)
    (k : Subfield ℂ) :
    count k A = 0 ↔ ∀ z ∈ B, IsAlgebraic k z := by
  rw [count_zero,h.form]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ mem_algebraic_iff k

end FiniteHilbert.Parameters
