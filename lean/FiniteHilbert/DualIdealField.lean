import FiniteHilbert.TerminalDescent
import FiniteHilbert.PresentationField

/-!
# Fields of individual ideals under annihilator duality
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

theorem stable_opposite_iff (p : Space H) (k : Subfield ℂ) :
    StableOver k (h.opposite p) ↔ StableOver k p :=
  ⟨fun hp ↦ by simpa only [h.opposite_opposite] using h.flip.opposite_stable hp,
    h.opposite_stable⟩

theorem opposite_field (k : Subfield ℂ) (p : Space H) :
    idealField k (h.opposite p) = idealField k p :=
  field_congr k (h.stable_opposite_iff p)

theorem opposite_rank (k : Subfield ℂ) (p : Space H) :
    idealRank k (h.opposite p) = idealRank k p :=
  rank_congr k (h.stable_opposite_iff p)

end FiniteHilbert.Terminal.Paired
