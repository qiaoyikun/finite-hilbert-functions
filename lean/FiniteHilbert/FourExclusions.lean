import FiniteHilbert.PencilCoreArrows
import FiniteHilbert.PencilOrderTest

/-! Four forbidden comparisons suffice once the determinant and the singular diagram are known. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

def Outside (i j : Fin 21) : Prop :=
  (Under j 3 ∧ Under 4 i) ∨ (Under j 8 ∧ Under 12 i) ∨
  (Under j 9 ∧ Under 18 i) ∨ (Under j 10 ∧ Under 13 i)

instance (i j : Fin 21) : Decidable (Outside i j) := by unfold Outside; infer_instance

set_option maxHeartbeats 2000000 in
theorem regular_cases_test (i j : Fin 12) (h : kind i = kind j ∨ kind i = 0 ∨ kind j = 3) :
    Under (reg i) (reg j) ∨ Under (reg j) (reg i) ∨ Outside (reg i) (reg j) := by
  revert i j
  decide

set_option maxHeartbeats 2000000 in
theorem cross_cases_test (i : Fin 9) (j : Fin 12) :
    Under (sing i) (reg j) ∨ Outside (sing i) (reg j) := by
  revert i j
  decide

structure Separated : Prop where
  cyclic : ¬fixed 4 ≤ fixed 3
  singular : ¬fixed 12 ≤ fixed 8
  square : ¬fixed 18 ≤ fixed 9
  cubic : ¬fixed 13 ≤ fixed 10

theorem Separated.exclude (h : Separated) {i j : Fin 21} (he : fixed i ≤ fixed j) :
    ¬Outside i j := by
  rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
  · exact h.cyclic ((core_le b).trans (he.trans (core_le a)))
  · exact h.singular ((core_le b).trans (he.trans (core_le a)))
  · exact h.square ((core_le b).trans (he.trans (core_le a)))
  exact h.cubic ((core_le b).trans (he.trans (core_le a)))

end FiniteHilbert.Segre.Four
