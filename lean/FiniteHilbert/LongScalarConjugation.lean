import FiniteHilbert.LongScalarList
import FiniteHilbert.ScalarConjugate
import FiniteHilbert.ConjugateOrder

/-! Compatibility of list parametrization with every automorphism of the ground field. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial
open FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u : Vec r} {v : Vec l}

open FiniteHilbert.ScalarTail

variable (hd : 2 ≤ d) (he : d ≤ e) (σ : ℂ ≃+* ℂ)

theorem twist_frame (i : Idx e d) : twist σ _ (frame hd he i) = frame hd he i := by
  rw [frame,Basis.reindex_apply,Pi.basisFun_apply]
  exact twist_basis σ _

theorem twist_point (t : Coeff) :
    twistOrder σ _ (point hd he t) = point hd he (σ ∘ t) := by
  have hr : σ ∘ rows t = rows (σ ∘ t) := by
    ext i
    simp [rows,apply_ite σ]
  rw [point,point]
  refine (twistClass_law σ _).trans (congrArg ofLaw (Subtype.ext ?_))
  exact (conjugate_scalar σ (twist_frame hd he σ) _).trans (congrArg _ hr)

theorem twist_polynomial (p : ℂ[X]) :
    twistOrder σ _ (atPolynomial hd he p) = atPolynomial hd he (p.map σ.toRingHom) := by
  rw [atPolynomial,atPolynomial,twist_point]
  congr 1
  ext i
  simp [decode,coeff_map,map_div₀]

theorem twist_origin : twistOrder σ _ (origin hd he) = origin hd he := by
  rw [origin,twist_polynomial,Polynomial.map_zero]

theorem twist_algebra (u : Vec r) :
    twistOrder σ _ (algebra hd he u) = algebra hd he (σ ∘ u) := by
  rw [algebra,algebra,twist_polynomial]
  simp [split,Polynomial.map_prod]

end FiniteHilbert.LongScalar
