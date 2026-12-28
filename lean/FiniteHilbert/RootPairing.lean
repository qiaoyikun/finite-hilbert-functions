import FiniteHilbert.RootFunctional
import FiniteHilbert.CyclicShiftRank
import Mathlib.LinearAlgebra.Dual.Defs

/-! The product pairing of a monic polynomial quotient. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Collision

variable {K : Type*} [Field K] {p d g : K[X]}

def productForm (hp : p.Monic) : AdjoinRoot p →ₗ[K] Dual K (AdjoinRoot p) :=
  LinearMap.mk₂ K (fun x y ↦ residue hp (x*y))
    (by intros; simp only [add_mul,map_add]) (by intros; simp only [smul_mul_assoc,map_smul])
    (by intros; simp only [mul_add,map_add]) (by intros; simp only [mul_smul_comm,map_smul])

theorem product_swap (hp : p.Monic) (x y : AdjoinRoot p) :
    productForm hp x y = productForm hp y x := congrArg (residue hp) (mul_comm x y)

theorem product_injective (hp : p.Monic) : Function.Injective (productForm hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  obtain ⟨k,hk⟩ := residue_detects hp hn
  exact hk (DFunLike.congr_fun hx _)

theorem product_adjoint (hp : p.Monic) (x y : AdjoinRoot p) :
    productForm hp (companionOp p x) y = productForm hp x (companionOp p y) := by
  change residue hp (AdjoinRoot.mk p Polynomial.X * x * y) =
    residue hp (x * (AdjoinRoot.mk p Polynomial.X * y))
  rw [mul_comm _ x,mul_assoc]

end FiniteHilbert.Segre.Collision
