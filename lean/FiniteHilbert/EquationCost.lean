import FiniteHilbert.EquationLine
import FiniteHilbert.FlowBound
import FiniteHilbert.RelationLoss

/-!
# The exact matrix term for a line of equations

Keep the parameter count of the stabilizing matrix instead of
replacing it by n². This makes small-rank fields affordable.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}
variable {T : Square (embDim H)}

theorem line_chart_cost (h : Shape H 1) (k : Subfield ℂ) (ht : T ∈ stabilizer a) :
    ∃ t : ℂ, trSize k (Set.range (coords (wordMap a)) ∪ entries T) + 1 ≤
      trSize k (entries T) + finrank ℂ ((induced h.degree T).eigenspace t) := by
  obtain ⟨t,Z,hz,hc,hu⟩ := plane_in_eigenspace h k ht
  have he := joint_bound k hz hu
  exact ⟨t,by omega⟩

theorem line_class_cost (h : Shape H 1) (k : Subfield ℂ) {x : Classes H}
    (hx : fiberDimension x < embDim H ^ 2 - 1) :
    ∃ (T : Square (embDim H)) (t : ℂ), ¬ Scalar T ∧
      count k x + embDim H ^ 2 + 1 ≤
        trSize ⊥ (entries T) + finrank ℂ ((induced h.degree T).eigenspace t) := by
  letI := prime_countable
  obtain ⟨p,hp,he⟩ := maximal_rank ⊥ x
  have hs := stabilizer_rank h (a := p) (b := x) hp
  obtain ⟨T,ht,hn,hf⟩ := fresh_matrix ⊥ (Set.finite_range (coords (wordMap p)))
    (stabilizer p) (by omega)
  obtain ⟨t,hu⟩ := line_chart_cost h ⊥ ht
  unfold idealRank at he
  have := count_antitone x (show (⊥ : Subfield ℂ) ≤ k from bot_le)
  exact ⟨T,t,hn,by omega⟩

end FiniteHilbert.Terminal.Flow
