import FiniteHilbert.QuadraticSystem
import FiniteHilbert.JordanRecord

/-!
# Joint bound for the two drops at a repeated quadratic weight

Record the centered matrix and use the chain probes for the second
dual kernel. Recovering the original operator costs just the center.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem repeated_cost (k : Subfield ℂ) (T : Square (embDim H)) (t : ℂ) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t t ≤ (embDim H)^2 + 1 := by
  obtain ⟨F,Z,hz,_,hr,hb⟩ := Strings.record (vectorTransport (embDim H))
    (stable_top (letters T - (t/2) • 1))
  have := Strings.quadratic_bound hd h T t F
  have := entries_bound k hz hr
  rw [finrank_top,Module.finrank_pi,Fintype.card_fin] at hb
  omega

end FiniteHilbert.Terminal.Quadrics
