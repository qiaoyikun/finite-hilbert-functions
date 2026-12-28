import FiniteHilbert.BinaryPolynomial

/-!
# The ordinary coefficients of a binary form

Index q denotes the exponent of Y, including q = 0.
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

variable {L M : HF} {d q : ℕ}

open MvPolynomial HilbertModality.PlaneCubic

def xy (L : HF) (q : ℕ) (hq : q ≤ deg L) : Form L :=
  homogeneousEquiv (two L) ⟨X (0 : Fin 2) ^ (deg L-q) * X (1 : Fin 2) ^ q,by
    have e := (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (deg L-q)).mul
      (isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) q)
    rw [Nat.sub_add_cancel hq] at e
    exact e⟩

theorem sample_xy (hq : q ≤ deg L) (x : Vec 2) :
    sample (H := two L) x (xy L q hq) = x 0 ^ (deg L-q) * x 1 ^ q := by
  rw [xy,sample_form]
  change aeval x (X 0 ^ (deg L-q) * X 1 ^ q) = _
  simp

theorem project_xy {A : Type} [CommRing A] [Algebra ℂ A] (π : Trunc (two L) →ₐ[ℂ] A)
    (hq : q ≤ deg L) :
    π (xy L q hq).val = π (truncVar (two L) (0 : Fin 2)) ^ (deg L-q) *
      π (truncVar (two L) (1 : Fin 2)) ^ q := by
  change π (proj (two L) (X (0 : Fin 2) ^ (deg L-q) * X (1 : Fin 2) ^ q)) = _
  simp only [map_mul,map_pow]
  rfl

theorem dehom_xy (hq : q ≤ deg L) :
    dehom L (xy L q hq) = Polynomial.X ^ (deg L-q) := by
  change aeval (R := ℂ) ![Polynomial.X,(1 : Polynomial ℂ)]
    ((homogeneousEquiv (two L)).symm (xy L q hq)).val = _
  rw [xy,LinearEquiv.symm_apply_apply]
  change aeval (R := ℂ) ![Polynomial.X,(1 : Polynomial ℂ)]
    (X 0 ^ (deg L-q) * X 1 ^ q) = _
  simp

end FiniteHilbert.BinaryForms
