import FiniteHilbert.DefectRanks
import FiniteHilbert.DefectDiagram
import FiniteHilbert.BottomGap
import FiniteHilbert.FixedLevels

/-! Exact dimensions and the unique exceptional arrow in F11b. -/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Eleven
open Presentation

variable (B : Frame)

theorem presentation_eq (i : Fin 7) :
    fiberDimension (diagram B i) = finrank ℂ (range (differential B (rep i))) :=
  ((words B (rep i)).fiber_rank (H := H) rfl (mem B _)).trans (rank_eq B _)

theorem steps : UnitSteps (Fin.val : Fin 7 → ℕ) := fun x y h ↦ (chain_cov x y).mp h

theorem dimensions (i : Fin 7) :
    fiberDimension (diagram B i) = withGap 5 1 i.val := by
  have hi := (fiberDimension_strictMono _).comp (diagram B).strictMono
  refine steps.squeeze_gap hi (a := 0) (b := Fin.last 6) Fin.zero_le Fin.le_last rfl ?_ ?_ ?_ i
  · exact (presentation_eq B 0).trans (rank_zero B)
  · intro j hj
    have he : j = 1 := Fin.ext ((chain_cov _ _).mp hj).symm
    rw [he,Function.comp_apply,presentation_eq]
    exact rank_one_lower B
  exact (presentation_eq B _).le.trans (rank_upper B _)

theorem dimension_list (i : Fin 7) :
    fiberDimension (diagram B i) = values i := by
  rw [dimensions]
  fin_cases i <;> rfl

theorem drop {i j : Fin 7} (h : j ⋖ i) :
    orbitDimension (diagram B i) - orbitDimension (diagram B j) = if j = 0 then 2 else 1 := by
  rw [gap_drop _ steps (dimensions B) h]
  fin_cases j <;> rfl

theorem exceptional (x y : Classes H) (h : Arrow x y) :
    orbitDimension x - orbitDimension y = 2 ↔ x = diagram B 1 ∧ y = diagram B 0 := by
  obtain ⟨i,rfl⟩ := (diagram B).surjective x
  obtain ⟨j,rfl⟩ := (diagram B).surjective y
  have hj := (apply_covBy_apply_iff (diagram B)).mp h
  have := (chain_cov _ _).mp hj
  rw [drop B hj,(diagram B).injective.eq_iff,(diagram B).injective.eq_iff]
  split <;> omega

end FiniteHilbert.Eleven
