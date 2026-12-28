import FiniteHilbert.VectorPolynomialTest
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Determinants over a commutative complex algebra preserve polynomial dependence. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.SymSq.Fixed

variable {d : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] {F G : Law d → R}

theorem PolyValue.const_mul (r : R) (h : PolyValue F) :
    PolyValue (fun b ↦ r * F b) := by
  induction h with
  | const v => exact .const _
  | add _ _ ih ig => simp only [mul_add]; exact ih.add ig
  | smul hp _ ih => simp only [mul_smul_comm]; exact .smul hp ih

theorem PolyValue.mul (h : PolyValue F) (g : PolyValue G) :
    PolyValue (fun b ↦ F b * G b) := by
  induction h with
  | const v => exact g.const_mul _
  | add _ _ ih ig => simp only [add_mul]; exact ih.add ig
  | smul hp _ ih => simp only [smul_mul_assoc]; exact .smul hp ih

theorem PolyValue.prod {ι : Type} {P : Law d → ι → R} (s : Finset ι)
    (h : ∀ i, PolyValue (fun b ↦ P b i)) : PolyValue (fun b ↦ ∏ i ∈ s, P b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih

theorem PolyValue.det {ι : Type} [DecidableEq ι] [Fintype ι] {M : Law d → Matrix ι ι R}
    (h : ∀ i j, PolyValue (fun b ↦ M b i j)) : PolyValue (fun b ↦ (M b).det) := by
  simp only [Matrix.det_apply']
  exact .sum _ fun σ ↦ .const_mul _ (.prod _ fun i ↦ h (σ i) i)

end FiniteHilbert.SymSq.Fixed
