import FiniteHilbert.LocalCoordinates
import FiniteHilbert.IdealCardinality

/-!
# Descent with a prescribed word chart and open condition
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

variable {H : HF} {a : Classes H} {w : QuotIndex H → Word H}
  {z : ChartIndex H → ℂ} {k : Subfield ℂ}
variable {U : Set (Space H)}

theorem form_in_chart (hw : (wordCoordinates a w).Nonempty)
    (ho : IsOpen U) (hn : (fiber a ∩ U).Nonempty) :
    Descent.HasForm k a ↔ ∃ p ∈ fiber a ∩ U, ∃ q,
      Normalized p (wordValue H ∘ w) q ∧ Set.range (coords q) ⊆ k := by
  constructor
  · intro ha
    obtain ⟨f,⟨x,hx,hf⟩,he⟩ := open_coordinate_test hw ho hn
    obtain ⟨p,q,hp,hq,rfl⟩ := mem_wordCoordinates.mp hx
    obtain ⟨b,⟨hb,g,hg,hg'⟩,hs⟩ := (stable_open_iff (basic_open _ f)
      ⟨p,hp,(hq.mem_basic f).mpr hf⟩).mp ha
    exact ⟨b,⟨hb,he b g hg hg'⟩,g,hg,hg.stable_iff.mp hs⟩
  rintro ⟨p,⟨hp,_⟩,q,hq,ht⟩
  exact form_of_stable hp (hq.stable_iff.mpr ht)

theorem form_iff_coordinates (hw : (wordCoordinates a w).Nonempty) :
    Descent.HasForm k a ↔ ∃ z ∈ wordCoordinates a w, Set.range z ⊆ k := by
  constructor
  · intro ha
    obtain ⟨p,⟨hp,_⟩,q,hq,ht⟩ := (form_in_chart hw isOpen_univ
      (by rw [Set.inter_univ]; exact fiber_nonempty a)).mp ha
    exact ⟨_,mem_wordCoordinates.mpr ⟨_,_,hp,hq,rfl⟩,ht⟩
  rintro ⟨z,hz,ht⟩
  exact coordinates_form hz ht

end FiniteHilbert.Presentation
