import FiniteHilbert.QuaternaryAnswer
import FiniteHilbert.QuaternaryMinorCriterion

/-! A finite test of isomorphism, strict degeneration and covers, on both sides. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

structure Comparison where
  same : Bool
  below : Bool
  edge : Bool
  deriving Repr

def compareLabels (a b : Label) : Comparison :=
  ⟨decide (a = b),decide (b ∈ a.below),decide (b ∈ a.targets)⟩

theorem compare_panel {H : HF} (P : Panel H) (a b : Label) :
    ((compareLabels a b).same ↔ P.labels a.vertex = P.labels b.vertex) ∧
    ((compareLabels a b).below ↔ P.labels b.vertex < P.labels a.vertex) ∧
    ((compareLabels a b).edge ↔ Arrow (P.labels a.vertex) (P.labels b.vertex)) := by
  rw [a.below_correct P,a.targets_correct P]
  simp [compareLabels,P.labels.injective.eq_iff,Label.injective.eq_iff]

variable {A B C D : Gram ℚ} {s t : Answer} (hs : answer A B = some s) (ht : answer C D = some t)

include hs ht

theorem compare_matrices :
    (compareLabels s.label t.label).same ↔ SameData (complexify A B) (complexify C D) :=
  (compare_panel outputPanel _ _).1.trans
    (classes_iff (answer_correct hs).1 (answer_correct ht).1)

theorem compare_orbits {x y : Classes [1,4,2]}
    (hx : law (complexify A B) ∈ orbit x) (hy : law (complexify C D) ∈ orbit y) :
    ((compareLabels s.label t.label).same ↔ x = y) ∧
    ((compareLabels s.label t.label).below ↔ y < x) ∧
    ((compareLabels s.label t.label).edge ↔ Arrow x y) := by
  have hs' : classify A B = some s.label := by rw [← answer_label,hs]; rfl
  have ht' : classify C D = some t.label := by rw [← answer_label,ht]; rfl
  rw [← decode_law hs' hx,← decode_law ht' hy]
  exact compare_panel outputPanel _ _

end FiniteHilbert.Segre.Four.Probe
