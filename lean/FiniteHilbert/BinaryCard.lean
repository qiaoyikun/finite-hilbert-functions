import FiniteHilbert.BinaryStrata

/-!
# Number of isomorphism classes on both terminal binary loci
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation

variable {d : ℕ}

theorem finite_degree (hd : 2 ≤ d) :
    (Finite (Classes (relations d)) ↔ d ≤ 3) ∧
    (Finite (Classes (outputs d)) ↔ d ≤ 3) := by
  have he : Finite (Classes (relations d)) ↔ d ≤ 3 := by
    rw [classes_finite_iff,finitelyManyClasses_iff_not_one]
    obtain ⟨hl,hu⟩ := modality hd
    constructor
    · intro h
      by_contra! hn
      exact h (modalityAtLeast_mono (by omega) hl)
    intro h
    rwa [Nat.sub_eq_zero_of_le h] at hu
  exact ⟨he,(Equiv.finite_iff (duality hd).dualEquiv).symm.trans he⟩

theorem infinite_top (hd : 4 ≤ d) :
    Nonempty (levelSet (relations d) 3 ≃ ℂ) ∧ Nonempty (levelSet (outputs d) 3 ≃ ℂ) := by
  have hb : 2 ≤ d := by omega
  have hi := finite_degree hb
  haveI : Infinite (Classes (relations d)) := not_finite_iff_infinite.mp
    (fun hf ↦ (by omega : ¬d ≤ 3) (hi.1.mp hf))
  haveI : Infinite (Classes (outputs d)) := not_finite_iff_infinite.mp
    (fun hf ↦ (by omega : ¬d ≤ 3) (hi.2.mp hf))
  exact ⟨(relationDiagram hb).top_continuum (by omega),
    (outputDiagram hb).top_continuum (by omega)⟩

theorem class_count (hd : 4 ≤ d) :
    Nonempty (Classes (profile 2 d d) ≃ ℂ) ∧ Nonempty (Classes (outputs d) ≃ ℂ) := by
  obtain ⟨h₁,h₂⟩ := both_modalities (d := d) (by omega)
  exact ⟨(continuum_iff_modality _).mpr (modalityAtLeast_mono (by omega) h₁.1),
    (continuum_iff_modality _).mpr (modalityAtLeast_mono (by omega) h₂.1)⟩

end FiniteHilbert.BinaryForms
