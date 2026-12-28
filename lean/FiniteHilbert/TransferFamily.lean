import FiniteHilbert.PolynomialGram
import FiniteHilbert.ChainMatrices
import Mathlib.LinearAlgebra.Basis.Prod

/-! Both Gram matrices vary polynomially on the target space. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {m p q h : ℕ} {t : ℂ}

abbrev Target (p q : ℕ) := Chains (p-1) (q+1)

def targetBasis (p q : ℕ) : Basis (Slots p q) ℂ (Target p q) :=
  (chainBasis (p-1)).prod (chainBasis (q+1))

def family (p q : ℕ) (t : ℂ) : Pair (Target p q) where
  base := gram (targetBasis p q) (entry p q t 0)
  next := gram (targetBasis p q) (entry p q t 1)
  base_swap := gram_swap _ (entry_symm p q t 0)
  next_swap := gram_swap _ (entry_symm p q t 1)

theorem entry_curve (p q u : ℕ) (i j : Slots p q) :
    ScalarCurve (fun t ↦ entry p q t u i j) := by
  cases i <;> cases j <;> simp only [entry]
  · simp only [longMoment,sub_eq_add_neg,← neg_one_mul ( (_ : ℂ)^2 * _)]
    exact (ScalarCurve.const _).add ((ScalarCurve.const (-1)).mul
      ((ScalarCurve.param.pow 2).mul (ScalarCurve.const _)))
  · exact (ScalarCurve.param.pow _).mul (ScalarCurve.const _)
  · exact (ScalarCurve.param.pow _).mul (ScalarCurve.const _)
  simp only [shortMoment]
  split
  · simp only [← neg_one_mul ((_ : ℂ)^_)]
    exact (ScalarCurve.const (-1)).mul (ScalarCurve.param.pow _)
  exact ScalarCurve.const 0

theorem family_curve (p q : ℕ) : PolynomialPair (family p q) :=
  ⟨gram_curve (targetBasis p q) (M := fun t ↦ entry p q t 0) (entry_curve p q 0),
   gram_curve (targetBasis p q) (M := fun t ↦ entry p q t 1) (entry_curve p q 1)⟩

theorem moving_presents (hq : q ≤ p) (ht : t ≠ 0) :
    Presents (nilPair p q) (family p q t).base (family p q t).next := by
  let f := (targetBasis p q).constr ℂ (moving p q t)
  have h (u : ℕ) := gram_subst (targetBasis p q) (M := entry p q t u)
    f (original p q t) (nilPair p q ^ u) (fun i j ↦ by
      simp only [f,Basis.constr_basis,moving_entry hq ht])
  refine ⟨original p q t,f,?_,?_⟩
  · simpa only [family,pow_zero,End.one_apply] using h 0
  simpa only [family,pow_one] using h 1

end FiniteHilbert.Segre.Deformation
