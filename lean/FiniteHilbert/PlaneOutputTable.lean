import FiniteHilbert.RationalRowZ
import FiniteHilbert.PlaneCubeExpansion
import FiniteHilbert.CubicWordTables
import FiniteHilbert.DualCoordinate
import FiniteHilbert.PlaneProbe

/-! The integral polar table directly from the ordinary coefficients. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
namespace FiniteHilbert.TernaryCubic.Input

open IntegralTable
def factor : Data ℤ := ![6,2,2,2,1,2,6,2,2,6]

def outputRow (c : Data ℚ) (i : Fin 10) : Entry (Fin 1) :=
  term (factor i * clear c i) 0

def outputTable (c : Data ℚ) := table (outputRow c)

theorem factor_correct (i : Fin 10) : (factor i : ℂ) * multinomial i = 6 := by
  fin_cases i <;> norm_num [factor,multinomial]

theorem scale_correct (c : Data ℚ) (i : Fin 10) :
    ((factor i * clear c i : ℤ) : ℂ) =
    (6 * (denom c : ℂ)) * polarPair.polar (equation c) (outputMon i) := by
  rw [Int.cast_mul,clear_cast,← show multinomial i * polarPair.polar (equation c) (outputMon i) =
      (c i : ℂ) from polar_coeff (ExactRank.extend c) i,← factor_correct i]
  ring

theorem read_output {R : Type} [CommRing R] [Algebra ℂ R]
    (π : Trunc outH →ₐ[ℂ] R) (i : Fin 10) :
    cubes (fun j ↦ π (truncVar outH j)) i = π (outputMon i).val := by
  fin_cases i <;> simp [outputMon,cubes]

theorem output_correct {c : Data ℚ} (hz : equation c ≠ 0) :
    (outputTable c).Represents (polarPair.dual (relShape.point hz)) := by
  let b := polarPair.opposite (relShape.line hz)
  have he : classOf b = polarPair.dual (relShape.point hz) := (polarPair.dual_class _).symm
  obtain ⟨Q⟩ := quotient_point he
  obtain ⟨w,hw,_,hprop⟩ := polarPair.dual_coordinate relShape hz Q
  let t := 6 * (denom c : ℂ)
  have ht : t ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast (denom_pos c).ne')
  apply table_correct (q := 1) Q (outputRow c) (fun _ ↦ t⁻¹ • w)
  · intro i
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hw
  intro i
  rw [read_output,hprop,outputRow,eval_term,scale_correct]
  symm
  rw [smul_smul,show 6 * (denom c : ℂ) = t from rfl,mul_comm t, mul_assoc,
    mul_inv_cancel₀ ht,mul_one]

end FiniteHilbert.TernaryCubic.Input
