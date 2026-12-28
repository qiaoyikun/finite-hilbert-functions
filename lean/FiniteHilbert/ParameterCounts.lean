import FiniteHilbert.ParameterMultiplicity

/-!
# Parameter levels on the full Hilbert function locus
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {H : HF} (k : Subfield ℂ) {n r : ℕ}

theorem positive_over (hr : 0 < r) :
    Nonempty ({a : Classes H // count k a = r} ≃ ℂ) ↔ ModalityAtLeast H r ∧ Available k r := by
  refine ⟨fun ⟨e⟩ ↦ (modality_over k H r).mpr ⟨_,(e.symm 0).property⟩,fun ⟨h,ha⟩ ↦ ?_⟩
  obtain ⟨j,_,hd⟩ := h
  exact Moduli.continuum_of_subset (S := {a | count k a = r})
    (fun _ h ↦ h.2) (stratum_continuum_over k hr hd ha)

theorem zero_over (H : HF) [Infinite (Classes H)] :
    Nonempty ({a : Classes H // count k a = 0} ≃ k) := by
  have hs : FixedFamily k ∅ (Set.univ : Set (Classes H)) := fun _ _ _ _ ↦ trivial
  simpa only [Set.mem_univ,true_and] using hs.zero_equiv (Set.empty_subset _)
    (Moduli.constructible_classes H) Set.infinite_univ

theorem spectrum_over (h : ModalityExactly H n) :
    Set.range (count (H := H) k) = Set.Iic n ∩ {r | Available k r} := by
  ext r
  rw [Set.mem_range,← modality_over,Set.mem_inter_iff,Set.mem_Iic,Set.mem_setOf_eq]
  exact and_congr (show ModalityAtLeast H r ↔ r ≤ n from
    ⟨fun hr ↦ le_of_not_gt fun ht ↦ h.2 (modalityAtLeast_mono ht hr),
      fun hr ↦ modalityAtLeast_mono hr h.1⟩) Iff.rfl

variable [Countable k]

theorem positive_count (hr : 0 < r) (h : ModalityAtLeast H r) :
    Nonempty ({a : Classes H // count k a = r} ≃ ℂ) :=
  (positive_over k hr).mpr ⟨h,available_countable k _⟩

theorem infinite_zero (h : ModalityAtLeast H 1) :
    Nonempty ({a : Classes H // count k a = 0} ≃ ℕ) := by
  letI : Infinite (Classes H) := not_finite_iff_infinite.mp fun hf ↦
    (finitelyManyClasses_iff_not_one H).mp ((classes_finite_iff H).mp hf) h
  obtain ⟨e⟩ := zero_over k H
  exact (nonempty_equiv_of_countable (α := k) (β := ℕ)).map e.trans

theorem spectrum (h : ModalityExactly H n) :
    Set.range (count (H := H) k) = Set.Iic n := by
  rw [spectrum_over k h]
  exact Set.inter_eq_self_of_subset_left (fun _ _ ↦ available_countable k _)

theorem positive_iff (hr : 0 < r) (h : ModalityExactly H n) :
    Nonempty ({a : Classes H // count k a = r} ≃ ℂ) ↔ r ≤ n := by
  have he : (∃ a : Classes H, count k a = r) ↔ r ≤ n := by
    change r ∈ Set.range (count (H := H) k) ↔ _
    rw [spectrum k h,Set.mem_Iic]
  exact ⟨fun ⟨e⟩ ↦ he.mp ⟨_,(e.symm 0).property⟩,
    fun hl ↦ positive_count k hr ((modality_iff k _ _).mpr (he.mpr hl))⟩

theorem modality_one (h : ModalityExactly H 1) :
    (∀ a : Classes H, count k a = 0 ∨ count k a = 1) ∧
    Nonempty ({a : Classes H // Descent.HasForm (fieldOf k ∅) a} ≃ ℕ) ∧
    Nonempty ({a : Classes H // count k a = 1} ≃ ℂ) := by
  obtain ⟨e⟩ := infinite_zero k h.1
  refine ⟨fun a ↦ ?_,⟨(Equiv.subtypeEquivRight (count_zero (H := H) k)).symm.trans e⟩,
    positive_count k (by decide) h.1⟩
  have hl := ((exactly_iff k H 1).mp h).2 (Set.mem_range_self a)
  omega

end FiniteHilbert.Parameters
