import FiniteHilbert.ConjugateLaw
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Use dual injectivity to realize arbitrary values of an independent family of functionals. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Compression

variable {k n r m : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem apply_basis (g : Dual ℂ (Vec k)) (x : Vec k) :
    g x = ∑ i, g (basisVector i) * x i := by
  calc
    _ = g (∑ i, x i • basisVector i) := congrArg g (Parameters.sum_basis x).symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem coordinates_surjective {b : Fin k → Dual ℂ E} (h : LinearIndependent ℂ b) :
    Function.Surjective (LinearMap.pi b) := by
  rw [← dualMap_injective_iff,injective_iff_map_eq_zero]
  intro g hg
  have hs : ∑ i, g (basisVector i) • b i = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply,smul_eq_mul]
    exact (apply_basis g (LinearMap.pi b x)).symm.trans (DFunLike.congr_fun hg x)
  have hz := Fintype.linearIndependent_iff.mp h _ hs
  exact LinearMap.ext fun x ↦ by rw [apply_basis]; simp only [hz,zero_mul,
    Finset.sum_const_zero,LinearMap.zero_apply]

end FiniteHilbert.Segre.Compression
