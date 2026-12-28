import FiniteHilbert.FrameDescent
import FiniteHilbert.SolutionParameters

/-!
# Parameter cost of a presentation and its moving frame

The cost of choosing a frame and a linear field is paid for on both
sides of a single transcendence-degree inequality.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}

def recorded (b : Basis (Fin r) ℂ (relations a))
    (j : Fin r → ↥(Exponents (embDim H) (lastDegree H))) :=
  Set.range (coords (wordMap a)) ∪ Set.range fun p : Fin r × Fin r ↦
    formCoeffs _ _ (frame b p.2) (j p.1)

theorem frame_cost (k : Subfield ℂ) (h : Shape H r) (b : Basis (Fin r) ℂ (relations a))
    (j : Fin r → ↥(Exponents (embDim H) (lastDegree H))) {T : Square (embDim H)}
    {B : Square r} (hf : frame b ∈ solutions (fieldMap _ T) B (lastDegree H)) :
    trSize k (recorded b j ∪ entries T) ≤ embDim H ^ 2 + r^2 +
      finrank ℂ (solutions (fieldMap _ T) B (lastDegree H)) := by
  obtain ⟨Z,hz,hs,hk⟩ := solution_parameters hf
  let U := entries T ∪ entries B ∪ Z
  have hu : U.Finite := ((entries_finite T).union (entries_finite B)).union hz
  have hl : recorded b j ∪ entries T ⊆ fieldOf k U := by
    have hc := hk (fieldOf k U) (subset_fieldOf k U)
    rintro x ((hx|⟨p,rfl⟩)|hx)
    · exact frame_defined h b hc hx
    · exact hc p.2 (j p.1).val
    exact subset_fieldOf k U (.inl (.inl hx))
  refine (trSize_le_of_subset k hu hl).trans ((trSize_le k hu).trans ?_)
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (entries_size T) (entries_size B))) hs)

theorem independent_cost (k : Subfield ℂ) [Countable k] (h : Shape H r) (a : Space H)
    (hs : 1 < finrank ℂ (stabilizer a)) :
    ∃ T ∈ stabilizer a, ¬ Scalar T ∧ ∃ B : Square r,
      idealRank k a + finrank ℂ (stabilizer a) ≤
        embDim H ^ 2 + finrank ℂ (solutions (fieldMap _ T) B (lastDegree H)) := by
  obtain ⟨b,j,hb⟩ := independent_frame k h a (Set.finite_range (coords (wordMap a)))
  have he : trSize k (recorded b j) = idealRank k a + r^2 := hb
  have hf : (recorded b j).Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨T,ht,hn,hr⟩ := fresh_matrix k hf (stabilizer a) hs
  obtain ⟨B,hB⟩ := frame_solution h b ht
  refine ⟨T,ht,hn,B,?_⟩
  have hu := frame_cost k h b j hB
  omega

end FiniteHilbert.Terminal.Flow
