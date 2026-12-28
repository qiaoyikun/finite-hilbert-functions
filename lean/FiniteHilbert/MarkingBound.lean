import FiniteHilbert.WeightMinimum
import FiniteHilbert.MarkingMinimum
import FiniteHilbert.IndependentOptimum

/-! The least degree is bounded by the weight profile, with equality on independent support. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Moments Polynomial
variable {m n t : ℕ} {L : Subfield ℂ} {hd : 2 ≤ d}

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
include hL

theorem markingDegree_weight (i : Fin d) : markingDegree L u ≤ weightCount u (mult u i) := by
  obtain ⟨t,ht,_⟩ := first_table hd u
  apply (markingDegree_le hL ht.1 i).trans
  rw [marked_degree ht.1 hL]
  refine le_trans ?_ (Marked.card_le_marks u (· = mult u i))
  simpa using Set.ncard_le_ncard (marked_subset hL i) (Marked.vectors u (· = mult u i)).finite_toSet

theorem markingDegree_bound : markingDegree L u ≤ profileBound u := by
  unfold profileBound
  split
  · exact (four_mark hL ‹_›).le
  obtain ⟨i,hi⟩ := (min_weight (by omega) u).1
  exact (markingDegree_weight hL i).trans hi.le

theorem IndependentSupport.attains (hu : IndependentSupport k u) (hK : L ≤ coefficientField k u) :
    markingDegree L u = profileBound u := by
  unfold profileBound
  split
  · exact four_mark hL ‹_›
  have he := (hu.best_large hL hK (by omega) (fun _ ↦ True)
    (n := sInf (weightSizes u))).mpr
  apply IsLeast.csInf_eq
  apply he
  rw [Set.setOf_true,Set.image_univ]
  exact min_weight (by omega) u

end FiniteHilbert.BinaryForms
