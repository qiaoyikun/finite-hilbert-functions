import FiniteHilbert.TerminalOrbitBound
import FiniteHilbert.LevelDimension
import FiniteHilbert.DimensionShifts

/-!
# Dimension bounds for a full-growth terminal profile

The lower bound for modality comes from the dimension of the full
locus and the pointwise orbit bound. It also covers full truncations.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)

include h

theorem deficit :
    ModalityAtLeast H (r * lastSize H + 1 - embDim H ^ 2) := by
  obtain ⟨a⟩ := h.exists_space
  apply modality_of_family (S := Set.univ) ⟨classOf a,Set.mem_univ _⟩
  intro b _
  rw [h.total_dimension,natDim_le_natDim]
  have hn := h.letters_pos
  have hn' : 0 < embDim H ^ 2 := by positivity
  have hb := h.projective_bound b
  have hl := h.orbit_bound b
  omega

theorem lower_modality {m : ℕ} (hm : embDim H ^ 2 + m ≤ r * lastSize H + 1) :
    ModalityAtLeast H m :=
  modalityAtLeast_mono (by omega) h.deficit

theorem finite_necessary (hf : Finite (Classes H)) : r * lastSize H < embDim H ^ 2 := by
  by_contra! he
  exact (finitelyManyClasses_iff_not_one H).mp ((classes_finite_iff H).mp hf)
    (h.lower_modality (m := 1) (by omega))

theorem aut_bound (a : Classes H) :
    embDim H * (radicalDim H - embDim H) + 1 ≤ derivations a := by
  have ht : fiberDimension a + derivations a = embDim H * radicalDim H :=
    (class_dimensions a _ (lawOrbit_refl _)).2
  have hn := h.letters_pos
  have hn' : 0 < embDim H ^ 2 := by positivity
  have hb := h.projective_bound a
  rw [Nat.mul_sub,← sq,← ht]
  have hm := Nat.mul_le_mul_left (embDim H) (emb_le_rad H)
  rw [← sq,← ht] at hm
  omega

end FiniteHilbert.Terminal.Shape
