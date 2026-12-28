import FiniteHilbert.CubicWordProducts
import FiniteHilbert.PlaneGrid

/-! The factors of three and six in the output convention. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

open HilbertModality.PlaneCubic

def outputMon (i : Fin 10) : W outH :=
  ⟨cubes (truncVar outH) i,cube_mem (truncVar_mem outH) i⟩

def multinomial : Data ℂ := ![1,3,3,3,6,3,1,3,3,1]

def linearCube (x : V) (i : Fin 10) : ℂ := multinomial i * cubes (components x) i

theorem linear_expansion (x : V) :
    lin outH (components x) = x.1 • truncVar outH (0 : Fin 3) +
      x.2.1 • truncVar outH (1 : Fin 3) + x.2.2 • truncVar outH (2 : Fin 3) := by
  rw [← expand (components x),map_sum,Fin.sum_univ_three]
  simp only [map_smul,lin_basis]
  rfl

set_option maxHeartbeats 600000 in
theorem power_expansion (x : V) :
    purePower outH (components x) = ∑ i, linearCube x i • outputMon i := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change lin outH (components x) ^ 3 = _
  rw [linear_expansion]
  have h3 : algebraMap ℂ (Trunc outH) 3 = 3 := map_ofNat _ _
  have h6 : algebraMap ℂ (Trunc outH) 6 = 6 := map_ofNat _ _
  have h2 : components x 2 = x.2.2 := rfl
  simp [Fin.sum_univ_succ,linearCube,multinomial,outputMon,cubes,Algebra.smul_def,
    show components x 0 = x.1 from rfl,show components x 1 = x.2.1 from rfl,h2,h3,h6]
  ring

theorem power_pair (c : Data ℂ) (x : V) :
    polarPair.polar (make c) (purePower outH (components x)) = polynomial c x := by
  rw [polarPair.polar_power,← make_eval,evaluate,eval_components]
  rfl

def polarData (c : Data ℂ) (i : Fin 10) : ℂ :=
  multinomial i * polarPair.polar (make c) (outputMon i)

theorem recover_polar (c : Data ℂ) (x : V) :
    polynomial (polarData c) x = polynomial c x := by
  rw [← power_pair c x,power_expansion,map_sum]
  simp only [map_smul,smul_eq_mul,linearCube]
  simp [Fin.sum_univ_succ,polarData,polynomial,cubes,show components x 0 = x.1 from rfl,
    show components x 1 = x.2.1 from rfl,show components x 2 = x.2.2 from rfl]
  ring

theorem polar_coeff (c : Data ℂ) (i : Fin 10) :
    multinomial i * polarPair.polar (make c) (outputMon i) = c i := by
  have he : polarData c = c := by
    rw [← grid_injective (polarData c)]
    simp only [recover_polar,grid_injective]
  exact congrFun he i

end FiniteHilbert.TernaryCubic.Input
