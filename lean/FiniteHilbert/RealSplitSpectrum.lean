import FiniteHilbert.SplitPolynomial
import FiniteHilbert.RealBase

/-! Exact real range and a rational class having no split real representative. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}
open Parameters Descent

theorem split_real_value {r : ℝ} (h : t.val = some (r : ℂ)) :
    Split realBase t ↔ r < -27/64 := by
  have hn : r ≠ -27/64 := by
    intro he
    apply t.property
    rw [h,he]
    norm_num [TerminalQuartic.special]
  rw [lt_iff_le_and_ne,and_iff_left hn,← real_root,split_equation h]
  constructor
  · rintro ⟨_,⟨z,rfl⟩,hz⟩
    refine ⟨z,Complex.ofRealHom.injective ?_⟩
    rw [map_equation,map_zero]
    exact hz
  rintro ⟨z,hz⟩
  refine ⟨Complex.ofRealHom z,⟨z,rfl⟩,?_⟩
  change equation (Complex.ofRealHom r) _ = _
  rw [← map_equation,hz,map_zero]

theorem split_real (t : Parameter) :
    Split realBase t ↔ t.val = none ∨ ∃ r : ℝ, t.val = some (r : ℂ) ∧ r < -27/64 := by
  constructor
  · intro h
    have hs := split_parameter h
    cases he : t.val with
    | none => exact .inl rfl
    | some x =>
      rw [he] at hs
      obtain ⟨r,hr⟩ := hs
      have e : x = (r : ℂ) := hr.symm
      subst x
      exact .inr ⟨r,rfl,(split_real_value he).mp h⟩
  rintro (h|⟨r,h,hr⟩)
  · exact split_harmonic _ h
  exact (split_real_value h).mpr hr

theorem zero_nonsplit (h : t.val = some 0) :
    HasForm (⊥ : Subfield ℂ) (generic t) ∧ ¬ Split realBase t := by
  refine ⟨(moving_form _ _).mpr (by rw [h]; exact Subfield.zero_mem _),?_⟩
  rw [split_real_value (r := 0) (by simpa using h)]
  norm_num

end FiniteHilbert.Segre.Four.Chart
