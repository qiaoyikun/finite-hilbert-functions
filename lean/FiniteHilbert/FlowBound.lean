import FiniteHilbert.FlowCost
import FiniteHilbert.ParameterBase
import FiniteHilbert.IdealSpectrum

/-!
# Bounding class parameters by one linear differential system

Choose an ideal of maximum rank in the presentation orbit. The extra
parameters in this ideal and its stabilizing field pay for all entries
of an ambient linear field. Only the solution space remains.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}

theorem class_bound (h : Shape H r) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    ∃ (T : Square (embDim H)) (B : Square r), ¬ Scalar T ∧
      count k x ≤ finrank ℂ (solutions (fieldMap _ T) B (lastDegree H)) := by
  letI := prime_countable
  obtain ⟨p,hp,he⟩ := maximal_rank ⊥ x
  have hs := stabilizer_rank h (a := p) (b := x) hp
  obtain ⟨T,_,ht,B,hu⟩ := independent_cost ⊥ h p (by omega)
  refine ⟨T,B,ht,(count_antitone x bot_le).trans ?_⟩
  omega

theorem hyperplane_bound (h : Shape H r) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    count k x + r * monomialCount (embDim H) (lastDegree H-1) ≤
      r * monomialCount (embDim H) (lastDegree H) := by
  obtain ⟨T,B,ht,he⟩ := class_bound h k hx
  exact (Nat.add_le_add_right he _).trans
    (field_dimension ht B (by have := h.degree; omega))

end FiniteHilbert.Terminal.Flow
