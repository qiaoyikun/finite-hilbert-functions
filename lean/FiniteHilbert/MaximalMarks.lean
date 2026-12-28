import FiniteHilbert.LabelledSupport
import FiniteHilbert.CoordinatePlanes
import FiniteHilbert.TranscendenceLimit
import FiniteHilbert.PrescribedMark

/-! Simultaneous attainment of the weight bounds over the base field. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Moments Descent Polynomial
variable {t m n : ℕ}

structure MaximalMarks (k : Subfield ℂ) (u : Vec d) extends TransitiveWeights k u where
  full : ∀ m, (Marked.vectors u (· = m)).card = weightBound u m

theorem maximal_marks (u : Vec d)
    (hk : ∀ m, 0 < weightCount u m → HasDegree k (weightCount u m)) :
    ∃ v, SameBlocks u v ∧ MaximalMarks k v := by
  letI := prime_countable
  obtain ⟨a,ha,hx⟩ := independent_blocks (u := u) (available_countable ⊥ _)
  rw [ha.profile.2] at hk
  obtain ⟨y,hy,_,h,hn⟩ := shaped_nodes hx hk (p := 1) one_ne_zero
  exact ⟨y ∘ slot a,fun i j ↦ (ha i j).trans (slot_blocks hy i j),h,hn⟩

variable (h : MaximalMarks k u) (hd : 2 ≤ d)
include h hd

theorem MaximalMarks.models :
    HasForm k ((relationDiagram hd).map u) ∧ HasForm k ((outputDiagram hd).map u) := by
  have hf := coefficientField_forms hd k u
  rw [h.coefficients] at hf
  exact hf

theorem MaximalMarks.optimal (P : ℕ → Prop) :
    IsLeast (markDegrees k u P) n ↔
      IsLeast ((fun i ↦ weightBound u (mult u i)) '' {i | P (mult u i)}) n := by
  rw [h.minimum hd]
  simp only [h.full]

theorem MaximalMarks.prescribed (hm : 0 < weightCount u m) : weightDegree k u m = weightBound u m := by
  apply IsLeast.csInf_eq
  apply (h.optimal hd _).mpr
  obtain ⟨i,rfl⟩ := weightCount_pos.mp hm
  refine ⟨⟨i,rfl,rfl⟩,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  change mult u j = mult u i at hj
  dsimp only
  rw [hj]

theorem MaximalMarks.unrestricted : markingDegree k u = profileBound u := by
  unfold profileBound
  split
  · exact four_mark (h.moduli hd).le ‹_›
  rename_i hs
  have hp : ¬ PairedOrSmall u := by
    rintro (h₁ | h₂)
    · omega
    · exact hs h₂.1.le
  apply IsLeast.csInf_eq
  apply (h.optimal hd _).mpr
  simp only [weightBound,if_neg hp,Set.setOf_true,Set.image_univ]
  exact min_weight (by omega) u

end FiniteHilbert.BinaryForms
