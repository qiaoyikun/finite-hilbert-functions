import FiniteHilbert.RootPairing

/-! Twist the nondegenerate product form by any unit of a monic quotient. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Compression

open Collision
variable {K : Type*} [Field K] {p q a b u v : K[X]} {m n r k : ℕ}

def weighted (hp : p.Monic) (a : K[X]) : AdjoinRoot p →ₗ[K] Dual K (AdjoinRoot p) :=
  (productForm hp).comp (times p a)

theorem weighted_apply (hp : p.Monic) (a : K[X]) (x y : AdjoinRoot p) :
    weighted hp a x y = residue hp (AdjoinRoot.mk p a * x * y) := rfl

theorem weighted_mk (hp : p.Monic) (u a b : K[X]) :
    weighted hp u (AdjoinRoot.mk p a) (AdjoinRoot.mk p b) =
      residue hp (AdjoinRoot.mk p (u*a*b)) := by
  rw [weighted_apply,← map_mul,← map_mul]

theorem weighted_injective (hp : p.Monic) (ha : IsUnit (AdjoinRoot.mk p a)) :
    Function.Injective (weighted hp a) := by
  intro x y e
  exact ha.mul_left_cancel (product_injective hp e)

theorem weighted_symm (hp : p.Monic) (a : K[X]) (x y : AdjoinRoot p) :
    weighted hp a x y = weighted hp a y x := by
  rw [weighted_apply,weighted_apply,mul_right_comm]

theorem weighted_times (hp : p.Monic) (a b : K[X]) (x y : AdjoinRoot p) :
    weighted hp a (times p b x) y = weighted hp a x (times p b y) := by
  simp only [weighted_apply,times,LinearMap.mulLeft_apply]
  congr 1
  ring

theorem weighted_shift (hp : p.Monic) (a : K[X]) (x y : AdjoinRoot p) :
    weighted hp a (companionOp p x) y = weighted hp a (companionOp p y) x :=
  (weighted_times hp a _ x y).trans (weighted_symm hp a _ _)

end FiniteHilbert.Segre.Compression
