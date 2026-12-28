import FiniteHilbert.PencilQuartics

/-! Necessary determinant conditions for regular quaternary comparisons. -/
noncomputable section
open HilbertModality FiniteHilbert.TerminalQuartic FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four

open scoped Classical

variable {i j : Fin 12} {t s : Parameter}

theorem quarticType_le {a b : Fin 4} (h : quarticType a ≤ quarticType b) :
    a = b ∨ a = 0 ∨ b = 3 := by
  change Below (quarticType a) (quarticType b) at h
  fin_cases a <;> fin_cases b <;> first | decide | simp [Below,quarticType] at h

theorem discrete_test (h : discrete j ≤ discrete i) :
    kind j = kind i ∨ kind j = 0 ∨ kind i = 3 := by
  have hh := roots_le quartic (table_represents i) (table_represents j)
    (table_roots i) (table_roots j) (by decide) h
  rw [quartic_values,quartic_values,OrderIso.le_iff_le] at hh
  exact quarticType_le hh

theorem generic_test (h : discrete j ≤ generic t) : kind j = 0 ∨ kind j = 1 := by
  have hh := roots_le quartic (simple_represents (roots_of_parameter t).choose_spec.1)
    (table_represents j) (singles_roots _) (table_roots j) (by decide) h
  rw [quartic_values,(roots_of_parameter t).choose_spec.2,OrderIso.le_iff_le] at hh
  change Below (quarticType (kind j)) (.regular t.val) at hh
  generalize kind j = a at *
  fin_cases a <;> first | decide | simp [Below,quarticType,t.property,Ne.symm t.property] at hh

theorem no_generic (h : generic t ≤ discrete i) : False := by
  have hh := roots_le quartic (table_represents i)
    (simple_represents (roots_of_parameter t).choose_spec.1)
    (table_roots i) (singles_roots _) (by decide) h
  rw [quartic_values,(roots_of_parameter t).choose_spec.2,OrderIso.le_iff_le] at hh
  change Below (.regular t.val) (quarticType (kind i)) at hh
  generalize kind i = a at hh
  fin_cases a <;> simp [Below,quarticType,t.property] at hh

theorem generic_le (h : generic s ≤ generic t) : s = t := by
  have hh := roots_le quartic (simple_represents (roots_of_parameter t).choose_spec.1)
    (simple_represents (roots_of_parameter s).choose_spec.1)
    (singles_roots _) (singles_roots _) (by decide) h
  rw [(roots_of_parameter t).choose_spec.2,(roots_of_parameter s).choose_spec.2,
    OrderIso.le_iff_le] at hh
  change Below (.regular s.val) (.regular t.val) at hh
  exact Subtype.ext (by simpa [Below] using hh)

end FiniteHilbert.Segre.Four
