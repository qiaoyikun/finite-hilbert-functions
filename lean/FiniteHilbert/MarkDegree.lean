import FiniteHilbert.PieceEquation

/-! Every separating evaluation generates exactly the field of the mark. -/
noncomputable section
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
open HilbertModality hiding X
namespace FiniteHilbert.Moments
open Parameters Descent
variable {d t m : ℕ} {u : Vec d} {i j : Fin d} {z : ℂ} {k L : Subfield ℂ}

variable {hd : 2 ≤ d} {P : ℕ → Prop}

variable (ht : Separates u t) (hL : moduliField k ((relationDiagram hd).map u) ≤ L)

include hL in
theorem marked_finite (i : Fin d) : (conjugates L (Marked.vector u i)).Finite :=
  (Marked.vectors u (· = mult u i)).finite_toSet.subset (marked_subset hL i)

include ht hL

theorem marked_adjoin (i : Fin d) :
    IntermediateField.adjoin L {sample u t i} =
      IntermediateField.adjoin L (Set.range (Marked.vector u i)) := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff]
  · rw [Set.singleton_subset_iff]
    exact sample_mem (L := (IntermediateField.adjoin L _).toSubfield)
      (IntermediateField.subset_adjoin _ _) t
  rintro _ ⟨r,rfl⟩
  apply (fixed_iff_mem (k := (IntermediateField.adjoin L {sample u t i}).toSubfield)).mp
  intro σ hs
  obtain ⟨hσ,he⟩ := fixes_adjoin_iff.mp hs
  exact congrFun ((sample_action ht hL (σ := σ) ⟨hσ,by simp⟩).mp (he _ rfl)) r

theorem marked_degree (i : Fin d) :
    (minpoly L (sample u t i)).natDegree = (conjugates L (Marked.vector u i)).ncard := by
  rw [← IntermediateField.adjoin.finrank (sample_integral hL t i),marked_adjoin ht hL,
    conjugates_degree (marked_finite hL i)]

theorem marked_divides {E : IntermediateField L ℂ} (hi : Set.range (Marked.vector u i) ⊆ E) :
    (minpoly L (sample u t i)).natDegree ∣ Module.finrank L E := by
  rw [← IntermediateField.adjoin.finrank (sample_integral hL t i),marked_adjoin ht hL]
  exact IntermediateField.finrank_dvd_of_le_right (IntermediateField.adjoin_le_iff.mpr hi)

theorem marked_realization (i : Fin d) :
    let E := IntermediateField.adjoin L {sample u t i}
    FiniteDimensional L E ∧ Module.finrank L E = (minpoly L (sample u t i)).natDegree ∧
      Set.range (Marked.vector u i) ⊆ E ∧
      HasForm E ((relationDiagram hd).map u) ∧ HasForm E ((outputDiagram hd).map u) := by
  have hi := sample_integral hL t i
  refine ⟨IntermediateField.adjoin.finiteDimensional hi,IntermediateField.adjoin.finrank hi,?_⟩
  dsimp only
  rw [marked_adjoin ht hL]
  exact ⟨IntermediateField.subset_adjoin _ _,Marked.models hd u i _ (IntermediateField.subset_adjoin _ _)⟩

end FiniteHilbert.Moments
