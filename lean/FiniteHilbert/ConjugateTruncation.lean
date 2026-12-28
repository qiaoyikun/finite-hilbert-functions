import FiniteHilbert.ConjugateLaw
import HilbertModality.Generators
import HilbertModality.Words

/-!
# Coefficient automorphisms of the truncated polynomial ring
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

def polyAut (n : ℕ) : Poly n ≃+* Poly n := MvPolynomial.mapEquiv (Fin n) σ

theorem polyAut_X {n : ℕ} (i : Fin n) :
    polyAut σ n (MvPolynomial.X i) = MvPolynomial.X i :=
  MvPolynomial.map_X _ _

theorem polyAut_ideal (n : ℕ) :
    Ideal.map (polyAut σ n).toRingHom (variableIdeal n) = variableIdeal n := by
  rw [variableIdeal,Ideal.map_span,← Set.range_comp]
  have h : (polyAut σ n).toRingHom ∘ (MvPolynomial.X : Fin n → Poly n) = MvPolynomial.X :=
    funext (polyAut_X σ)
  rw [h]

theorem polyAut_cutoff (H : HF) :
    Ideal.map (polyAut σ (embDim H)).toRingHom (cutoff H) = cutoff H := by
  rw [cutoff,Ideal.map_pow,polyAut_ideal]

def truncAut (H : HF) : Trunc H ≃+* Trunc H :=
  Ideal.quotientEquiv _ _ (polyAut σ _) (polyAut_cutoff σ H).symm

theorem truncAut_mk (p : Poly (embDim H)) :
    truncAut σ H (Ideal.Quotient.mk (cutoff H) p) =
      Ideal.Quotient.mk (cutoff H) (polyAut σ _ p) :=
  Ideal.quotientEquiv_mk _ _ _ _ _

theorem truncAut_var (i : Fin (embDim H)) :
    truncAut σ H (truncVar H i) = truncVar H i := by
  rw [truncVar,truncAut_mk,polyAut_X]

theorem truncAut_scalar (H : HF) (c : ℂ) :
    truncAut σ H (algebraMap ℂ (Trunc H) c) = algebraMap ℂ (Trunc H) (σ c) := by
  rw [← Ideal.Quotient.mk_algebraMap,← Ideal.Quotient.mk_algebraMap,truncAut_mk]
  exact congrArg _ (MvPolynomial.map_C _ _)

theorem truncAut_smul (c : ℂ) (x : Trunc H) :
    truncAut σ H (c • x) = σ c • truncAut σ H x := by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,truncAut_scalar]

theorem truncAut_word (w : Word H) :
    truncAut σ H (wordValue H w) = wordValue H w := by
  rw [wordValue,truncAut_mk,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases w i with
  | none => exact map_one _
  | some j => exact polyAut_X σ j

set_option synthInstance.maxHeartbeats 80000 in
theorem truncAut_power (H : HF) (n : ℕ) :
    Ideal.map (truncAut σ H).toRingHom (plusIdeal H ^ n) = plusIdeal H ^ n := by
  rw [Ideal.map_pow,plusIdeal_eq_span,Ideal.map_span,← Set.range_comp]
  have h : (truncAut σ H).toRingHom ∘ truncVar H = truncVar H :=
    funext (truncAut_var σ)
  rw [h]

end FiniteHilbert.Presentation
