import FiniteHilbert.RelativeDrop
import FiniteHilbert.FiniteFields

/-!
# Parameters, dimensions and valencies along an arrow

An increase in the number of parameters forces continuum many
specializations of the very same dimension as the target, so the
drop is at least two. A decrease forces continuum many sources at
the target of a cover.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {a b : Classes H} {k : Subfield ℂ}

theorem growing_specialization (hab : b ≤ a) (h : count k a < count k b) :
    orbitDimension b + 2 ≤ orbitDimension a ∧
    Nonempty ({c : Classes H // c < a ∧ orbitDimension c = orbitDimension b ∧
      count k c = count k b} ≃ ℂ) := by
  have hl : b < a := lt_of_le_of_ne hab (fun he ↦ h.ne (congrArg (count k) he.symm))
  have hd := tableMax_strictMono k H hl
  unfold tableMax at hd
  refine ⟨by omega,moving_over_class h fun σ hσ ha ↦ ⟨?_,hσ.dimension _,hσ.count_eq _⟩⟩
  exact lt_of_lt_of_eq ((twistOrder σ H).strictMono hl) ha

theorem drop_one (k : Subfield ℂ) (hab : b ≤ a)
    (hd : orbitDimension b + 1 = orbitDimension a) : count k b ≤ count k a := by
  rcases hab.eq_or_lt with rfl | hl
  · exact le_rfl
  exact count_mono_of_field (field_of_drop_one k hl hd)

theorem rising_arrow (hab : Arrow a b) (h : count k a < count k b) :
    orbitDimension b + 2 ≤ orbitDimension a ∧
    Nonempty ({c : Classes H // Arrow a c ∧ orbitDimension c = orbitDimension b ∧
      count k c = count k b} ≃ ℂ) := by
  refine ⟨(growing_specialization hab.1.le h).1,moving_over_class h ?_⟩
  intro σ hσ ha
  have he := (twist_arrow σ a b).mpr hab
  rw [ha] at he
  exact ⟨he,hσ.dimension b,hσ.count_eq b⟩

theorem falling_arrow (hab : Arrow a b) (h : count k b < count k a) :
    Nonempty ({c : Classes H // Arrow c b ∧ orbitDimension c = orbitDimension a ∧
      count k c = count k a} ≃ ℂ) := by
  refine moving_over_class h ?_
  intro σ hσ hb
  have he := (twist_arrow σ a b).mpr hab
  rw [hb] at he
  exact ⟨he,hσ.dimension a,hσ.count_eq a⟩

theorem count_le_of_finite_targets (k : Subfield ℂ)
    (hab : Arrow a b) [Finite (Targets a)] : count k b ≤ count k a :=
  count_mono_of_field (field_of_finite_targets k hab)

theorem count_le_of_finite_sources (k : Subfield ℂ)
    (hab : Arrow a b) [Finite (Sources b)] : count k a ≤ count k b :=
  count_mono_of_field (field_of_finite_sources k hab)

theorem count_eq_of_finite_sides (k : Subfield ℂ)
    (hab : Arrow a b) [Finite (Targets a)] [Finite (Sources b)] : count k a = count k b :=
  count_eq_of_field (field_eq_of_finite_sides k hab)

end FiniteHilbert.Parameters
