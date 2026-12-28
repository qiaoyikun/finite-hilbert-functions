import FiniteHilbert.FactorPowerRank
import FiniteHilbert.ShiftImage

/-! Shifting multiplication by X in the quotient algebra. -/
noncomputable section
open Module LinearMap Polynomial FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Collision

variable {K : Type*} [Field K] {p d g : K[X]}
variable {t : K} {m j : ℕ}

def companionOp (p : K[X]) : End K (AdjoinRoot p) := times p Polynomial.X

theorem companion_shift (p : K[X]) (t : K) :
    shift (companionOp p) t = times p (Polynomial.X - Polynomial.C t) := by
  apply LinearMap.ext
  intro x
  simp only [shift_apply,companionOp,times,LinearMap.mulLeft_apply,map_sub,sub_mul,
    Algebra.smul_def]
  rfl

theorem times_pow (p g : K[X]) (j : ℕ) : (times p g)^j = times p (g^j) := by
  induction j with
  | zero =>
    apply LinearMap.ext
    intro x
    simp [times]
  | succ j ih =>
    rw [pow_succ,ih,pow_succ]
    apply LinearMap.ext
    intro x
    simp [times,mul_assoc]

theorem companion_nullity (hp : p.Monic) (q : K[X])
    (he : p = (Polynomial.X - Polynomial.C t)^m * q)
    (hq : IsCoprime q (Polynomial.X - Polynomial.C t)) (j : ℕ) :
    finrank K (LinearMap.ker (shift (companionOp p) t ^ j)) = min j m := by
  rw [companion_shift,times_pow,factor_nullity hp (monic_X_sub_C _) he hq,
    natDegree_X_sub_C,one_mul]

end FiniteHilbert.Segre.Collision
