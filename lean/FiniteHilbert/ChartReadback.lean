import FiniteHilbert.ChartQuartic
import FiniteHilbert.SegreParameter
import FiniteHilbert.QuarticReadback

/-! Identify the quartic parameter of each member of the three-point chart. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
open TerminalQuartic

def label (x : ℂ) := (form x).parameter

theorem label_formula (x : ℂ) :
    label x = if q (x-1) = 0 then none else
      some (-27 * p (x-1)^3 / (64 * q (x-1)^2)) := by
  rw [label,Q.parameter,form_I,form_J]
  by_cases h : q (x-1) = 0
  · simp [h]
  rw [if_neg (div_ne_zero h (by norm_num)),if_neg h,Option.some.injEq]
  field_simp
  ring

theorem chart_value (hx : Good x) :
    ∃ t : Parameter, simple (good_iff.mp hx) = generic t ∧ label x = t.val := by
  obtain ⟨t,he⟩ := parameter_of_roots (good_iff.mp hx)
  have hh := form_has x
  rw [he] at hh
  refine ⟨t,(generic_eq _ t).mpr he,?_⟩
  have hp := parameter_eq hh (diagram_has _) (not_null x)
  simpa only [label,TerminalQuartic.Vertex.form,parameter_regular] using hp

theorem generic_iff (hx : Good x) (t : Parameter) :
    simple (good_iff.mp hx) = generic t ↔ label x = t.val := by
  obtain ⟨u,h₁,h₂⟩ := chart_value hx
  rw [h₁,h₂,generic_injective.eq_iff,Subtype.ext_iff]

theorem label_iff (hx : Good x) (hy : Good y) :
    simple (good_iff.mp hx) = simple (good_iff.mp hy) ↔ label x = label y := by
  obtain ⟨t,h₁,h₂⟩ := chart_value hy
  rw [h₁,h₂,generic_iff hx]

end FiniteHilbert.Segre.Four.Chart
