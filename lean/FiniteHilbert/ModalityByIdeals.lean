import FiniteHilbert.IdealSpectrum

/-!
# Bounding modality by counting coefficients of an ideal

A bound throughout any nonempty open part of an orbit allows one to
deduct its full dimension. The open part can depend on the class.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

variable {H : HF} {a : Classes H} {U : Set (Space H)}
variable (k : Subfield ℂ) [Countable k]

theorem count_le_on_open (ho : IsOpen U) (hn : (fiber a ∩ U).Nonempty) (m : ℕ) :
    count k a ≤ m ↔ ∀ p ∈ fiber a ∩ U, idealRank k p ≤ m + fiberDimension a := by
  constructor
  · intro hm p hp
    exact (rank_bounds k hp.1).1.2.trans (Nat.add_le_add_right hm _)
  intro h
  obtain ⟨p,hp,he⟩ := (local_ranks k ho hn (count k a + fiberDimension a)).mpr
    ⟨⟨Nat.le_add_right _ _,le_rfl⟩,available_countable k _⟩
  exact Nat.le_of_add_le_add_right (he.symm.trans_le (h p hp))

theorem modality_by_ideals (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔
      ∀ p : Space H, idealRank k p ≤ m + fiberDimension (classOf p) := by
  rw [atMost_iff k]
  constructor
  · intro h p
    exact (rank_bounds k (a := classOf p) (p := p) rfl).1.2.trans
      (Nat.add_le_add_right ((count_le_iff k _).mpr (h _)) _)
  intro h a
  obtain ⟨p,hp,he⟩ := maximal_rank k a
  have hu := h p
  rw [he,show classOf p = a from hp] at hu
  exact (count_le_iff k _).mp (Nat.le_of_add_le_add_right hu)

theorem modality_by_open_ideals (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔ ∀ a : Classes H, ∃ U : Set (Space H), IsOpen U ∧
      (fiber a ∩ U).Nonempty ∧ ∀ p ∈ fiber a ∩ U, idealRank k p ≤ m + fiberDimension a := by
  rw [atMost_iff k]
  constructor
  · intro h a
    have he : (fiber a ∩ Set.univ).Nonempty := by rw [Set.inter_univ]; exact fiber_nonempty a
    exact ⟨_,isOpen_univ,he,(count_le_on_open k isOpen_univ he m).mp
      ((count_le_iff k a).mpr (h a))⟩
  intro h a
  obtain ⟨_,ho,hn,hu⟩ := h a
  exact (count_le_iff k a).mp ((count_le_on_open k ho hn m).mpr hu)

end FiniteHilbert.Presentation
