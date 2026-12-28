import FiniteHilbert.SignedProjectionFields
import FiniteHilbert.QuarticTables
import FiniteHilbert.SignedIntegral
import FiniteHilbert.ProperSubfield

/-!
# Lifting a quartic over its field of definition
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

open Descent

theorem square_criterion (k : Subfield ℂ) (s : ℂ) (hs : s ≠ 0) :
    (∃ X, project X = TerminalQuartic.diagram (.regular (some s)) ∧ HasForm k X) ↔
      ∃ t ∈ k, t^2 = TerminalQuartic.special / s := by
  constructor
  · rintro ⟨X,h,hk⟩
    obtain ⟨v,rfl⟩ := diagram.surjective X
    rw [project_diagram,TerminalQuartic.diagram.injective.eq_iff] at h
    rw [hasForm_iff] at hk
    rcases v with _|_|_|_|(_|t) <;> simp [forget,forgetParameter,Ne.symm hs] at h
    have he := (div_eq_iff (pow_ne_zero 2 h.1)).mp h.2
    exact ⟨t,hk,(eq_div_iff hs).mpr (by rw [mul_comm,he])⟩
  rintro ⟨t,ht,he⟩
  have hn := div_ne_zero TerminalQuartic.special_ne hs
  have hz : t ≠ 0 := fun h ↦ hn (by rw [← he,h]; norm_num)
  have h : TerminalQuartic.special/t^2 = s := by
    rw [he,div_div_cancel₀ TerminalQuartic.special_ne]
  exact ⟨diagram (regular (some t)),by simp [project_diagram,forget,forgetParameter,hz,h],
    (hasForm_iff _ _).mpr ht⟩

theorem integral_lift (U : Classes TerminalQuartic.H) :
    (∃ X, project X = U ∧ HasForm ℤ X) ↔
      ∃ X, project X = U ∧ HasForm (⊥ : Subfield ℂ) X := by
  apply exists_congr
  intro X
  obtain ⟨v,rfl⟩ := diagram.surjective X
  rw [integral_iff,hasForm_iff]

theorem real_obstruction :
    let U := TerminalQuartic.diagram (.regular (some (27/64)))
    HasForm ℤ U ∧ ∀ X, project X = U → ¬ HasForm ℝ X := by
  intro U
  let v := regular (some Complex.I)
  have he : project (diagram v) = U := by
    norm_num [v,project_diagram,forget,forgetParameter,TerminalQuartic.special,Complex.I_sq,U]
  constructor
  · rw [← he,project_diagram,TerminalQuartic.integral_iff,
      ← TerminalQuartic.hasForm_iff,← project_diagram,project_form]
    simp only [v,Vertex.value,Complex.I_sq]
    exact (⊥ : Subfield ℂ).neg_mem (one_mem _)
  intro X hX hr
  have hf := hr.fixed (σ := Complex.conjAe.toRingEquiv) (fun r ↦ Complex.conj_ofReal r)
  have hn : Complex.I ≠ -Complex.I := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  rcases project_fiber.mp (hX.trans he.symm) with rfl|rfl
  · rw [fixed_iff] at hf
    exact hn (by simpa [v,Vertex.value] using hf.symm)
  rw [involution_diagram,fixed_iff] at hf
  exact hn (by simpa [v,Vertex.reverse,Vertex.value] using hf)

end FiniteHilbert.BinaryPencil
