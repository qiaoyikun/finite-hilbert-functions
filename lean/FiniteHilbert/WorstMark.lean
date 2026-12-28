import FiniteHilbert.MarkingBound

/-!
# The exact worst case for a prescribed multiplicity profile

A profile describes the unordered weights. The maximizing example
can even be chosen with the original equality pattern of the indices.
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Moments
variable (hd : 2 ≤ d) (k : Subfield ℂ) (u : Vec d) (hk : Available k (distinct u))
variable (F : Vec d → Subfield ℂ)
  (hL : ∀ v, moduliField k ((relationDiagram hd).map v) ≤ F v)
  (hK : ∀ v, F v ≤ coefficientField k v)

include hk hL hK

theorem worst_mark :
    IsGreatest ((fun v ↦ markingDegree (F v) v) '' {v | SameProfile u v}) (profileBound u) := by
  constructor
  · obtain ⟨v,hv,hi⟩ := independent_blocks hk
    exact ⟨v,hv.profile,(hi.attains (hL v) (hK v)).trans hv.profile.bound.symm⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (markingDegree_bound (hL v)).trans (SameProfile.bound hv).ge

theorem guaranteed_mark :
    (∀ v, SameProfile u v → HasMark (F v) v) ↔
      distinct u ≤ 4 ∨ ∃ m, weightCount u m = 1 := by
  rw [← profileBound_one (by omega)]
  obtain ⟨⟨v,hv,he⟩,hmax⟩ := worst_mark hd k u hk F hL hK
  refine ⟨fun h ↦ he.symm.trans ((markingDegree_one (hL v)).mpr (h v hv)),?_⟩
  intro he' w hw
  apply (markingDegree_one (hL w)).mp
  exact le_antisymm ((hmax ⟨w,hw,rfl⟩).trans he'.le) (markingDegree_pos (hL w))

end FiniteHilbert.BinaryForms
