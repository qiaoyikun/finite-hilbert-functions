import FiniteHilbert.PresentationField
import FiniteHilbert.LocalCoordinates

/-!
# The intrinsic rank of a presentation

The maximal number of parameters of an ideal is the intrinsic class
count plus its presentation dimension, subject to the ambient bound.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

variable {H : HF} {a : Classes H} {p : Space H}
variable (k : Subfield ℂ)

theorem wordMap_mem (hp : p ∈ fiber a) :
    ∃ w, coords (wordMap p) ∈ wordCoordinates a w := by
  obtain ⟨w,hw⟩ := (has_word_map p).choose_spec
  exact ⟨w,mem_wordCoordinates.mpr ⟨_,_,hp,hw,rfl⟩⟩

theorem rank_bounds (hp : p ∈ fiber a) :
    idealRank k p ∈ Set.Icc (count k a) (count k a + fiberDimension a) ∧
      Available k (idealRank k p) := by
  obtain ⟨_,hz⟩ := wordMap_mem hp
  exact (coordinates_over k ⟨_,hz⟩ _).mp ⟨_,hz,rfl⟩

theorem local_ranks {U : Set (Space H)} (ho : IsOpen U)
    (hn : (fiber a ∩ U).Nonempty) (n : ℕ) :
    (∃ p ∈ fiber a ∩ U, idealRank k p = n) ↔
      n ∈ Set.Icc (count k a) (count k a + fiberDimension a) ∧ Available k n := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact rank_bounds k hp.1
  intro h
  obtain ⟨w,hw⟩ := exists_words a
  obtain ⟨p,hp,f,hf,he⟩ := (local_coordinates k hw ho hn n).mpr h
  exact ⟨p,hp,(hf.ideal_rank k).trans he⟩

theorem ideal_spectrum (a : Classes H) (n : ℕ) :
    (∃ p ∈ fiber a, idealRank k p = n) ↔
      n ∈ Set.Icc (count k a) (count k a + fiberDimension a) ∧ Available k n := by
  simpa only [Set.inter_univ] using local_ranks k isOpen_univ
    (show (fiber a ∩ Set.univ).Nonempty by rw [Set.inter_univ]; exact fiber_nonempty a) n

theorem maximal_rank [Countable k] (a : Classes H) :
    ∃ p ∈ fiber a, idealRank k p = count k a + fiberDimension a :=
  (ideal_spectrum k a _).mpr ⟨⟨Nat.le_add_right _ _,le_rfl⟩,available_countable k _⟩

theorem minimal_rank (a : Classes H) :
    ∃ p ∈ fiber a, idealRank k p = count k a := by
  refine (ideal_spectrum k a _).mpr ⟨⟨le_rfl,Nat.le_add_right _ _⟩,?_⟩
  rw [← code_rank]
  exact trSize_available k (Set.finite_range _)

end FiniteHilbert.Presentation
