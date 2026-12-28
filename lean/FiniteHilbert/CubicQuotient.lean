import FiniteHilbert.CubicPair
import FiniteHilbert.DiagonalTest

/-!
# The two cubic equations in the local algebra
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.CubicPair

variable {a : Space H} {A : LocalModel} (Q : QuotientMap a A)

theorem lin_two (t : Vec 2) : lin H t = t 0 • x + t 1 • y := by
  have h := congrArg (lin H) (expand t)
  rw [Fin.sum_univ_two,map_add,map_smul,map_smul,lin_basis,lin_basis] at h
  exact h.symm

theorem kill_mixed {z : Trunc H} (hz : z ∈ plusIdeal H ^ 2) : x * y * z = 0 := by
  have h := Ideal.mul_mem_mul
    (Ideal.mul_mem_mul (truncVar_mem H (0 : Fin 2)) (truncVar_mem H (1 : Fin 2))) hz
  rw [← pow_two,← pow_add,show 2+2 = lastDegree H+1 from rfl,plusIdeal_nilpotent,
    Ideal.mem_bot] at h
  exact h

variable (ha : plane a = relations)

include ha

theorem cubes : Q.π x ^ 3 = Q.π y ^ 3 := by
  have h : first ∈ plane a := ha.symm ▸
    (show first ∈ relations from Submodule.subset_span (by simp))
  have he := (Q.kernel _).mpr ((plane_mem _ _).mp h)
  change Q.π ((term 0 0).val - (term 1 1).val) = 0 at he
  rw [term_val,term_val,← pow_succ,← pow_succ,map_sub,map_pow,map_pow,sub_eq_zero] at he
  exact he

theorem mixed : Q.π x ^ 2 * Q.π y = 0 := by
  have h : second ∈ plane a := ha.symm ▸
    (show second ∈ relations from Submodule.subset_span (by simp))
  have he := (Q.kernel _).mpr ((plane_mem _ _).mp h)
  rw [second,term_val,map_mul,map_pow] at he
  exact he

theorem separate {c d : ℂ}
    (h : algebraMap ℂ A.carrier c * Q.π x ^ 3 +
      algebraMap ℂ A.carrier d * (Q.π y ^ 2 * Q.π x) = 0) : c = 0 ∧ d = 0 := by
  apply quotient_independent
  rw [← ha,plane_mem,← Q.kernel]
  change Q.π (c • (term 0 0).val + d • (term 1 0).val) = 0
  rw [term_val,term_val,← pow_succ,map_add,map_smul,map_smul,map_pow,map_mul,map_pow,
    Algebra.smul_def,Algebra.smul_def]
  exact h

end FiniteHilbert.Terminal.CubicPair
