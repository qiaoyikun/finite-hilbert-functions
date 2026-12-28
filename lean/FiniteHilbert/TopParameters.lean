import FiniteHilbert.TopLevel
import FiniteHilbert.ParameterMultiplicity

/-!
# How many parameters occur on the largest orbits?

For an irreducible locus of presentation dimension d the largest
orbits realize every count through d minus their dimension, subject
only to availability over the given ground field.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Parameters

variable {H : HF} {d m : ℕ} (hi : IsIrreducible (Set.univ : Set (Classes H)))
  (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d)

include hi hd

theorem top_parameters (k : Subfield ℂ) :
    (∃ a ∈ topLevel H, count k a = m) ↔ maxFiber H + m ≤ d ∧ Available k m := by
  rw [topLevel_eq,← stratum_over,topLevel_dim hi hd,natDim_le_natDim]
  exact and_congr_left' (by omega)

theorem top_positive (k : Subfield ℂ) (hm : 0 < m) :
    Nonempty ({a : Classes H // a ∈ topLevel H ∧ count k a = m} ≃ ℂ) ↔
      maxFiber H + m ≤ d ∧ Available k m := by
  refine ⟨fun ⟨e⟩ ↦ (top_parameters hi hd k).mp ⟨_,(e.symm 0).property⟩,?_⟩
  rintro ⟨hs,ha⟩
  rw [topLevel_eq]
  apply stratum_continuum_over k hm _ ha
  rw [topLevel_dim hi hd,natDim_le_natDim]
  omega

theorem top_algebraic (k : Subfield ℂ) (hs : maxFiber H < d) :
    Nonempty ({a : Classes H // a ∈ topLevel H ∧ count k a = 0} ≃ k) := by
  rw [topLevel_eq]
  apply stratum_algebraic_over k
  rw [topLevel_dim hi hd,natDim_le_natDim]
  omega

theorem maximal_positive (k : Subfield ℂ) (hm : 0 < m)
    (hs : maxFiber H + m ≤ d) (ha : Available k m) :
    Nonempty ({a : Classes H // IsMax a ∧ count k a = m} ≃ ℂ) :=
  Moduli.continuum_of_subset (S := {a | IsMax a ∧ count k a = m})
    (T := {a | a ∈ topLevel H ∧ count k a = m})
    (fun _ h ↦ ⟨topLevel_maximal h.1,h.2⟩)
    ((top_positive hi hd k hm).mpr ⟨hs,ha⟩)

theorem largest_continuum (hs : maxFiber H < d) :
    Nonempty (↥(topLevel H) ≃ ℂ) ∧ Nonempty ({a : Classes H // IsMax a} ≃ ℂ) := by
  letI : Countable ↥(⊥ : Subfield ℂ) := prime_countable
  have hm : Nonempty (↥(topLevel H) ≃ ℂ) :=
    Moduli.continuum_of_subset (T := {a | a ∈ topLevel H ∧ count ⊥ a = 1})
      (fun _ h ↦ h.1) ((top_positive hi hd ⊥ (by decide : 0 < 1)).mpr
        ⟨hs,available_countable ⊥ _⟩)
  exact ⟨hm,Moduli.continuum_of_subset (S := {a | IsMax a}) (fun _ h ↦ topLevel_maximal h) hm⟩

end FiniteHilbert.Parameters
