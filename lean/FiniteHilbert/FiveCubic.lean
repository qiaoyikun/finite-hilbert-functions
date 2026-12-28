import FiniteHilbert.LongScalarCanonicalLift
import Mathlib.Tactic.ComputeDegree

/-! The centered monic cubic and the weights of its coefficients. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar.Five

variable {e : ℕ} {p q a b : ℂ} {s t : Option ℂ}


def cubic (p q : ℂ) : ℂ[X] := X^3 + C p*X + C q

theorem cubic_degree (p q : ℂ) : (cubic p q).natDegree = 3 := by
  rw [cubic]
  compute_degree!

theorem cubic_monic (p q : ℂ) : (cubic p q).Monic := by
  rw [Monic,leadingCoeff,cubic_degree]
  simp [cubic,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]

@[simp] theorem cubic_low (p q : ℂ) : (cubic p q).coeff 0 = q := by
  simp [cubic,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]

@[simp] theorem cubic_linear (p q : ℂ) : (cubic p q).coeff 1 = p := by
  simp [cubic,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]

@[simp] theorem cubic_quadratic (p q : ℂ) : (cubic p q).coeff 2 = 0 := by
  simp [cubic,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]

theorem second (u : Vec 3) : (split u).coeff 2 = -∑ i, u i := by
  simpa [split] using prod_X_sub_C_coeff_card_pred Finset.univ u (by simp)

theorem depressed {u : Vec 3} (hu : ∑ i, u i = 0) :
    split u = cubic ((split u).coeff 1) ((split u).coeff 0) := by
  have he : (split u).coeff 3 = 1 := by
    simpa [leadingCoeff] using (split_monic u).leadingCoeff
  have h := Polynomial.as_sum_range_C_mul_X_pow (split u)
  rw [h]
  conv_rhs => rw [← h]
  simp [Finset.sum_range_succ,second,hu,he,cubic]
  ring


theorem cubic_roots (p q : ℂ) :
    ∃ u : Vec 3, (∑ i, u i) = 0 ∧ cubic p q = split u := by
  have h : ∃ u : Vec (cubic p q).natDegree, cubic p q = split u := by
    obtain ⟨u,hu⟩ := factorize (cubic_monic p q).ne_zero
    rw [(cubic_monic p q).leadingCoeff,map_one,one_mul] at hu
    exact ⟨u,hu⟩
  rw [cubic_degree] at h
  obtain ⟨u,hu⟩ := h
  exact ⟨u,by simpa [← hu] using (second u).symm,hu⟩

theorem affine_cubic :
    Affine (cubic p q) (cubic a b) ↔ ∃ w : ℂ, w ≠ 0 ∧ a = w^2*p ∧ b = w^3*q := by
  constructor
  · intro h
    obtain ⟨u,hu,hp⟩ := cubic_roots p q
    obtain ⟨v,hv,ha⟩ := cubic_roots a b
    rw [hp,ha] at h
    obtain ⟨w,hw,hs⟩ := dilation_of_centered hu hv h
    rw [← ha,← hp] at hs
    exact ⟨w,hw,by simpa using hs 2 (by decide),by simpa using hs 3 le_rfl⟩
  rintro ⟨w,hw,rfl,rfl⟩
  refine ⟨0,w,w^3,hw,pow_ne_zero _ hw,fun z ↦ ?_⟩
  simp [cubic]
  ring

end FiniteHilbert.LongScalar.Five
