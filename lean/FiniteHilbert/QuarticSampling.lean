import FiniteHilbert.QuarticInput
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Recover a binary quartic in binomial coordinates, including the value at infinity. -/
open HilbertModality Module
namespace FiniteHilbert.Segre.Four.Probe

open Polynomial TerminalQuartic

def interpolate (e a u v w : ℚ) : Input :=
  let h := u+v-2*a-2*e
  let d := (w-a-16*e-2*h-u+v)/24
  ⟨a,(u-v)/8-d,h/12,d,e⟩

noncomputable def binomial (p : ℂ[X]) : Q :=
  ⟨p.coeff 0,p.coeff 1/4,p.coeff 2/6,p.coeff 3/4,p.coeff 4⟩

theorem binomial_eval {p : ℂ[X]} (hp : p.natDegree ≤ 4) (t : ℂ) :
    ((binomial p).shear t).a = p.eval t := by
  rw [eval_eq_sum_range' (show p.natDegree < 5 from Nat.lt_succ_of_le hp)]
  simp only [binomial,Q.shear,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty]
  ring

theorem interpolate_eq {p : ℂ[X]} (hp : p.natDegree ≤ 4) {e a u v w : ℚ}
    (he : (e : ℂ) = p.coeff 4) (ha : (a : ℂ) = p.eval 0)
    (hu : (u : ℂ) = p.eval 1) (hv : (v : ℂ) = p.eval (-1)) (hw : (w : ℂ) = p.eval 2) :
    (interpolate e a u v w).cast = binomial p := by
  ext <;> simp only [Input.cast,interpolate,binomial] <;> push_cast <;>
    simp only [he,ha,hu,hv,hw,← binomial_eval hp,binomial,Q.shear] <;> ring

end FiniteHilbert.Segre.Four.Probe
