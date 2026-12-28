import FiniteHilbert.TerminalForms
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-!
# Linear divisors

A linear form that divides another linear form is a scalar factor.
We use total degree so that no choice of new variables is needed.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace FiniteHilbert.Terminal.Flow

variable {n d r : ℕ}

variable {L f : Poly n}

theorem degree_bound (h : L ∣ f) (hf : f ≠ 0) :
    totalDegree L ≤ totalDegree f := by
  obtain ⟨g,rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)]
  exact Nat.le_add_right _ _

theorem of_degree_zero (hf : f ≠ 0) (h : totalDegree f = 0) : IsUnit f := by
  have he := totalDegree_eq_zero_iff_eq_C.mp h
  have hn : MvPolynomial.coeff 0 f ≠ 0 := by
    intro e
    exact hf (he.trans (C_eq_zero.mpr e))
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hn).map C

theorem linear_prime (h : L.IsHomogeneous 1) (hn : L ≠ 0) : Prime L := by
  have he := h.totalDegree hn
  apply Irreducible.prime
  constructor
  · intro hu
    have ht := degree_bound (hu.dvd (a := (1 : Poly n))) one_ne_zero
    rw [totalDegree_one,he] at ht
    omega
  intro a b hab
  rw [hab] at he hn
  have ha := left_ne_zero_of_mul hn
  have hb := right_ne_zero_of_mul hn
  rw [totalDegree_mul_of_isDomain ha hb] at he
  by_cases hz : totalDegree a = 0
  · exact Or.inl (of_degree_zero ha hz)
  exact Or.inr (of_degree_zero hb (by omega))

theorem linear_dvd (h : L.IsHomogeneous 1) (hf : f.IsHomogeneous 1)
    (hd : L ∣ f) : ∃ c : ℂ, f = c • L := by
  by_cases hz : f = 0
  · exact ⟨0,by rw [zero_smul,hz]⟩
  obtain ⟨g,rfl⟩ := hd
  have hl := left_ne_zero_of_mul hz
  have he := hf.totalDegree hz
  rw [totalDegree_mul_of_isDomain hl (right_ne_zero_of_mul hz),h.totalDegree hl] at he
  refine ⟨MvPolynomial.coeff 0 g,?_⟩
  rw [smul_eq_C_mul,← totalDegree_eq_zero_iff_eq_C.mp (show totalDegree g = 0 by omega),mul_comm]

theorem degree_linear_pow (h : L.IsHomogeneous 1) (hn : L ≠ 0) (m : ℕ) :
    totalDegree (L ^ m) = m := by
  simpa using (h.pow m).totalDegree (pow_ne_zero m hn)

end FiniteHilbert.Terminal.Flow
