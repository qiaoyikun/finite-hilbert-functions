import FiniteHilbert.PlaneClasses

/-! A unisolvent ten-point grid over any field of characteristic zero. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

abbrev Data (R : Type) := Fin 10 → R
abbrev Triple (R : Type) := R × R × R

variable {R : Type}

/-- Ordinary coefficients, in decreasing lexicographic order. -/
def polynomial [CommRing R] (c : Data R) (p : Triple R) :=
  let (x,y,z) := p
  c 0*x^3 + c 1*x^2*y + c 2*x^2*z + c 3*x*y^2 + c 4*x*y*z +
  c 5*x*z^2 + c 6*y^3 + c 7*y^2*z + c 8*y*z^2 + c 9*z^3

def grid [CommRing R] (i : Fin 10) : Triple R :=
  match i.val with
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | 2 => (0,0,1)
  | 3 => (1,1,0)
  | 4 => (1,-1,0)
  | 5 => (1,0,1)
  | 6 => (1,0,-1)
  | 7 => (0,1,1)
  | 8 => (0,1,-1)
  | _ => (1,1,1)

def interpolate [Field R] (p : Data R) (i : Fin 10) : R :=
  match i.val with
  | 0 => p 0
  | 1 => (p 3-p 4)/2-p 1
  | 2 => (p 5-p 6)/2-p 2
  | 3 => (p 3+p 4)/2-p 0
  | 4 => p 9-p 3-p 5-p 7+p 0+p 1+p 2
  | 5 => (p 5+p 6)/2-p 0
  | 6 => p 1
  | 7 => (p 7-p 8)/2-p 2
  | 8 => (p 7+p 8)/2-p 1
  | _ => p 2

set_option maxHeartbeats 600000 in
theorem interpolate_grid [Field R] [CharZero R] (p : Data R) (i : Fin 10) :
    polynomial (interpolate p) (grid i) = p i := by
  fin_cases i <;> dsimp [interpolate,polynomial,grid] <;> ring

set_option maxHeartbeats 600000 in
theorem grid_injective [Field R] [CharZero R] (c : Data R) :
    interpolate (fun i ↦ polynomial c (grid i)) = c := by
  funext i
  fin_cases i <;> dsimp [interpolate,polynomial,grid] <;> ring

open Module

noncomputable def make (c : Data ℂ) : W relH :=
  c 0 • mon 0 0 0 + c 1 • mon 0 0 1 + c 2 • mon 0 0 2 + c 3 • mon 0 1 1 +
  c 4 • mon 0 1 2 + c 5 • mon 0 2 2 + c 6 • mon 1 1 1 + c 7 • mon 1 1 2 +
  c 8 • mon 1 2 2 + c 9 • mon 2 2 2

theorem make_eval (c : Data ℂ) (p : V) : evaluate (make c) p = polynomial c p := by
  simp only [make,eval_add,eval_smul,eval_mon]
  simp [components,polynomial]
  ring

noncomputable def samples : W relH →ₗ[ℂ] Vec 10 :=
  LinearMap.pi fun i ↦ sample (H := relH) (coords.symm (grid i))

theorem samples_apply (z : W relH) (i : Fin 10) :
    samples z i = evaluate z (grid i) := rfl

theorem samples_surjective : Function.Surjective samples := by
  intro y
  refine ⟨make (interpolate y),?_⟩
  funext i
  rw [samples_apply,make_eval,interpolate_grid]

theorem samples_injective : Function.Injective samples := by
  have := finiteDimensional_trunc relH
  have he : finrank ℂ (W relH) = finrank ℂ (Vec 10) := by
    rw [relShape.size,finrank_pi,Fintype.card_fin]
    rfl
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr samples_surjective

theorem make_ne_zero (c : Data ℂ) : make c ≠ 0 ↔ ∃ i, polynomial c (grid i) ≠ 0 := by
  rw [← samples_injective.ne_iff,map_zero,Function.ne_iff]
  simp only [samples_apply,make_eval,Pi.zero_apply]

end FiniteHilbert.TernaryCubic.Input
