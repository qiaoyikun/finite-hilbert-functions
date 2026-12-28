import FiniteHilbert.IndependentAction
import FiniteHilbert.IndependentMarks
import FiniteHilbert.OptimalMark

/-! A nonempty multiplicity stratum is a single field orbit over every intermediate field. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Moments Polynomial
variable {hd : 2 ≤ d} {t m : ℕ} {L : Subfield ℂ}

variable (hu : IndependentSupport k u)
  (hL : moduliField k ((relationDiagram hd).map u) ≤ L) (hK : L ≤ coefficientField k u)

include hu hL hK

theorem IndependentSupport.orbit (i : Fin d) :
    conjugates L (Marked.vector u i) =
      (Marked.vectors u (· = mult u i) : Set (Vec (d+1))) := by
  refine Set.Subset.antisymm (marked_subset hL i) ?_
  intro v hv
  obtain ⟨j,hj,rfl⟩ := Marked.mem_vectors.mp hv
  obtain ⟨σ,hσ,he⟩ := hu.swap (i := i) (j := j) (Eq.symm hj)
  have hf : σ (u i) = u j := (congrFun he i).trans (Equiv.swap_apply_left _ _)
  exact ⟨σ,⟨fun z hz ↦ hσ.1 _ (hK hz),hσ.2⟩,vector_of_coefficients hσ hf⟩

theorem IndependentSupport.irreducible (ht : Separates u t) (m : ℕ) :
    Irreducible (markedOver hL t (· = m)) ↔ ∃ i, mult u i = m := by
  rw [marked_irreducible ht]
  refine ⟨fun ⟨i,hi,_⟩ ↦ ⟨i,hi⟩,?_⟩
  rintro ⟨i,rfl⟩
  refine ⟨i,rfl,fun j hj ↦ ?_⟩
  rw [hu.orbit hL hK]
  exact Marked.mem_vectors.mpr ⟨j,hj,rfl⟩

theorem IndependentSupport.degree (ht : Separates u t) (i : Fin d) :
    (minpoly L (sample u t i)).natDegree = (Marked.vectors u (· = mult u i)).card := by
  rw [marked_degree ht hL,hu.orbit hL hK]
  simp

theorem IndependentSupport.factor (ht : Separates u t) (i : Fin d) :
    (minpoly L (sample u t i)).map (algebraMap L ℂ) = levelPoly u t (mult u i) := by
  have hf := (hu.irreducible hL hK ht (mult u i)).mpr ⟨i,rfl⟩
  have he := minpoly.eq_of_irreducible_of_monic hf
    ((markedOver_zero hL).mpr ⟨i,rfl,rfl⟩) (markedOver_monic _ _ _)
  rw [← he,markedOver_level]

end FiniteHilbert.BinaryForms
