import FiniteHilbert.TerminalFormula
import FiniteHilbert.TerminalOpenCounts

/-!
# All parameter counts on every nonempty open of a terminal diagram

The maximum-orbit locus supplies the examples. The terminal modality
formula rules out a larger parameter count anywhere in the diagram.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.Terminal.Flow FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r)
include h

theorem all_count_le (k : Subfield ℂ) (x : Classes H) :
    count k x ≤ r * lastSize H + 1 - embDim H ^ 2 := by
  letI := prime_countable
  apply (count_antitone x (show (⊥ : Subfield ℂ) ≤ k from bot_le)).trans
  exact (count_le_iff ⊥ x).mpr ((atMost_iff ⊥ _ _).mp h.formula.2 x)

theorem all_open_counts (k : Subfield ℂ) {U : Set (Classes H)}
    (hu : IsOpen U) (hn : U.Nonempty) (m : ℕ) :
    (∃ x ∈ U, count k x = m) ↔
      m ≤ r * lastSize H + 1 - embDim H ^ 2 ∧ Available k m := by
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨h.all_count_le k x,count_available k x⟩
  intro hm
  obtain ⟨x,hx,he⟩ := (h.open_counts k hu hn m).mpr hm
  exact ⟨x,hx.2,he⟩

end FiniteHilbert.Terminal.Shape
