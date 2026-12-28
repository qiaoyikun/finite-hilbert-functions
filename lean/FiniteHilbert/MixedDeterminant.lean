import FiniteHilbert.PencilDet
import FiniteHilbert.FourSingularModel

/-! The polar matrix restricted to any ternary subspace factors through three rows. -/
noncomputable section
open Matrix HilbertModality HilbertModality.Conics FiniteHilbert.Pencils FiniteHilbert.SymSq
namespace FiniteHilbert.SingularPencil.FourVariables

def mixed (x : Fin 3 → Vec 4) (c d : ℂ) : Mat :=
  Matrix.of fun i j ↦ ![x j 0,c*x j 1+d*x j 2,x j 3] i

def core (c : ℂ) : Mat := !![0,2,0;2,0,0;0,0,2*c]

theorem mixed_entry (x : Fin 3 → Vec 4) (c d : ℂ) (i j : Fin 3) :
    ((mixed x c d)ᵀ * core c * mixed x c d) i j =
      2 * (c * (x i 0*x j 1 + x i 1*x j 0 + x i 3*x j 3) +
        d * (x i 0*x j 2 + x i 2*x j 0)) := by
  simp [mixed,core,Matrix.mul_apply,Fin.sum_univ_three]
  ring

theorem mixed_linear (x : Fin 3 → Vec 4) (c d : ℂ) :
    (mixed x c d).det = c*(mixed x 1 0).det + d*(mixed x 0 1).det := by
  simp [Matrix.det_fin_three,mixed]
  ring

theorem mixed_det (x : Fin 3 → Vec 4) (c d : ℂ) :
    ((mixed x c d)ᵀ * core c * mixed x c d).det =
      (c*(mixed x 1 0).det+d*(mixed x 0 1).det)^2 * (-8*c) := by
  have h : (core c).det = -8*c := by
    simp [Matrix.det_fin_three,core]
    ring
  rw [det_mul,det_mul,det_transpose,h,mixed_linear x c d]
  ring

end FiniteHilbert.SingularPencil.FourVariables
