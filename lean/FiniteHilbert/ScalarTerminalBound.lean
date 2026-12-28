import FiniteHilbert.ScalarEuler
import FiniteHilbert.RelationRank

/-!
# Presentation orbit bounds for a binary algebra given by a scalar table
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert
open Presentation

theorem ScalarTail.terminal_bounds {H : HF} {d : ℕ}
    (B : ScalarTail.Frame d d (radicalDim H)) (c : ScalarTail.Coeff)
    (hd : 2 ≤ d) (hn : embDim H = 2) (hm : ScalarTail.law B c ∈ X H) :
    1 ≤ fiberDimension (ofLaw (H := H) ⟨ScalarTail.law B c,hm⟩) ∧
    fiberDimension (ofLaw (H := H) ⟨ScalarTail.law B c,hm⟩) ≤ 3 := by
  rw [(ScalarTail.chart B c hd le_rfl).fiber_rank hn hm,ScalarTail.test_rank]
  simpa only [Nat.sub_self] using And.intro
    (ScalarTail.rank_lower B c hd le_rfl) (ScalarTail.rank_projective B c hd)

end FiniteHilbert
