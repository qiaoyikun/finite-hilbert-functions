import FiniteHilbert.WeightRigidity
import FiniteHilbert.MarkingBound

/-! The degree needed to mark a point of a prescribed weight. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Moments Polynomial
variable {m n t : ℕ} {L : Subfield ℂ} {hd : 2 ≤ d}

def weightDegree (L : Subfield ℂ) (u : Vec d) (m : ℕ) :=
  sInf (markDegrees L u (· = m))

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
include hL

theorem weightDegree_least (hm : 0 < weightCount u m) :
    IsLeast (markDegrees L u (· = m)) (weightDegree L u m) := by
  obtain ⟨t,ht,_⟩ := first_table hd u
  obtain ⟨i,_,hi⟩ := optimal_mark ht.1 hL (P := (· = m)) (weightCount_pos.mp hm)
  rwa [weightDegree,hi.csInf_eq]

theorem weightDegree_bound (hm : 0 < weightCount u m) : weightDegree L u m ≤ weightBound u m := by
  obtain ⟨i,rfl⟩ := weightCount_pos.mp hm
  obtain ⟨t,ht,_⟩ := first_table hd u
  obtain ⟨hf,he,hv,_⟩ := marked_realization ht.1 hL i
  apply le_trans (b := (minpoly L (sample u t i)).natDegree)
  · exact (weightDegree_least hL hm).2 ⟨_,hf,he,i,rfl,hv⟩
  rw [marked_degree ht.1 hL]
  refine le_trans ?_ (vector_bound u (mult u i))
  simpa using Set.ncard_le_ncard (marked_subset hL i) (Marked.vectors u (· = mult u i)).finite_toSet

theorem IndependentSupport.at_weight (hu : IndependentSupport k u) (hK : L ≤ coefficientField k u)
    (hm : 0 < weightCount u m) : weightDegree L u m = weightBound u m := by
  apply IsLeast.csInf_eq
  apply (hu.best hL hK (· = m)).mpr
  obtain ⟨i,rfl⟩ := weightCount_pos.mp hm
  refine ⟨⟨i,rfl,hu.count_eq _⟩,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  change mult u j = mult u i at hj
  dsimp only
  rw [hj,hu.count_eq]

end FiniteHilbert.BinaryForms
