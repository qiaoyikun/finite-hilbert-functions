import FiniteHilbert.NormalForms
import FiniteHilbert.Rows
import HilbertModality.OneShape
import HilbertModality.FiniteDecision

/-!
# The two lists as statements about normal forms

The zero-parameter case is finite. Precisely one parameter is
necessary on the companion's modality-one list.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {H : HF}

theorem normal_forms_zero (H : HF) :
    Nonempty (NormalForms H 0) ↔ Finite (Classes H) := by
  rw [← modality_normal_forms_iff,classes_finite_iff,finitelyManyClasses_iff_not_one]
  rfl

theorem normal_forms_finite_rows (ha : Admissible H) :
    Nonempty (NormalForms H 0) ↔ Nonempty (Row H) := by
  rw [normal_forms_zero,finite_classes_iff_shape ha,Row.complete]

theorem normal_forms_one (H : HF) :
    Nonempty (NormalForms H 1) ∧ ¬ Nonempty (NormalForms H 0) ↔ ModalityExactly H 1 := by
  rw [← modality_normal_forms_iff,← modality_normal_forms_iff,ModalityAtMost,
    ModalityAtMost,not_not,and_comm]
  rfl

theorem normal_forms_one_list (ha : Admissible H) :
    Nonempty (NormalForms H 1) ∧ ¬ Nonempty (NormalForms H 0) ↔ OneShape H := by
  rw [normal_forms_one,modality_one_iff_shape ha]

theorem normal_forms_at_most_one (ha : Admissible H) :
    Nonempty (NormalForms H 1) ↔ Nonempty (Row H) ∨ OneShape H := by
  rw [← modality_normal_forms_iff,modality_at_most_one_iff_shape ha,Row.complete]

end FiniteHilbert.Parameters
