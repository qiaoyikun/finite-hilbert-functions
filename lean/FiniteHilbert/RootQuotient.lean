import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The natural projection between two polynomial quotients. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Collision

variable {K : Type*} [Field K] {p d g : K[X]}

theorem eval_divisor (h : d ∣ p) : Polynomial.aeval (AdjoinRoot.root d) p = 0 :=
  (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_eq_zero.mpr h)

def reduce (h : d ∣ p) : AdjoinRoot p →ₗ[K] AdjoinRoot d :=
  (AdjoinRoot.liftHom p (AdjoinRoot.root d) (eval_divisor h)).toLinearMap

theorem reduce_mk (h : d ∣ p) (a : K[X]) :
    reduce h (AdjoinRoot.mk p a) = AdjoinRoot.mk d a := by
  unfold reduce
  rw [AlgHom.toLinearMap_apply,AdjoinRoot.liftHom_mk,AdjoinRoot.aeval_eq]

theorem reduce_onto (h : d ∣ p) : Function.Surjective (reduce h) := by
  intro y
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective y
  exact ⟨_,reduce_mk h a⟩

theorem reduce_zero (h : d ∣ p) (a : K[X]) :
    AdjoinRoot.mk p a ∈ LinearMap.ker (reduce h) ↔ d ∣ a := by
  rw [LinearMap.mem_ker,reduce_mk,AdjoinRoot.mk_eq_zero]

end FiniteHilbert.Segre.Collision
