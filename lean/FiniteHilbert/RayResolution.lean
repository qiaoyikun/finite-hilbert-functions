import FiniteHilbert.KernelRows

/-! Solve the two scalar equations without dividing by a repeated slope. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

def component (s t : ℂ) (v : Vec 2) : ℂ :=
  if s = t then v 0 / 2 else atSlope t v / (s-t)

theorem resolve_rays {s t : ℂ} {v : Vec 2} (h : s = t → atSlope s v = 0) :
    v = component s t v • ray s + component t s v • ray t := by
  by_cases e : s = t
  · subst t
    rw [component,if_pos rfl,← add_smul,add_halves]
    exact ray_of_zero (h rfl)
  rw [component,component,if_neg e,if_neg (Ne.symm e),atSlope_apply,atSlope_apply]
  have hs := sub_ne_zero.mpr e
  have ht := sub_ne_zero.mpr (Ne.symm e)
  funext i
  fin_cases i <;> simp [ray] <;> field_simp <;> ring

def diagonal_adjust (s d : ℂ) (v : Vec 2) := atSlope s v / (2*(s-d))

theorem adjust_zero {s : ℂ} (h : d ≠ s) (v : Vec 2) :
    let c := diagonal_adjust s d v
    atSlope s (v + c • ray d + c • ray d) = 0 := by
  dsimp only [diagonal_adjust]
  rw [map_add,map_add,map_smul,atSlope_ray,smul_eq_mul]
  have := sub_ne_zero.mpr h.symm
  field_simp
  ring

end FiniteHilbert.Segre.Compression
