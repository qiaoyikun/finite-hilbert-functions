import FiniteHilbert.FlowMatrix

/-!
# Differentiating monomial relations

A nondiagonal coefficient records the ordered pair of variables
replaced. There can be no cancellation between such replacements.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace FiniteHilbert.Terminal.Flow

open Finsupp (single)

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ

def unitMon {n : ℕ} (m : Exponent n) : Poly n := MvPolynomial.monomial m 1

variable {n : ℕ} {i j u v : Fin n} {m : Exponent n} {D : Finset (Exponent n)}

def replace (m : Exponent n) (i j : Fin n) := m - single i 1 + single j 1

theorem replace_self (hi : i ∈ m.support) : replace m i i = m :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))

theorem replace_smaller (hi : i ∈ m.support) (hj : i ≠ j) : replace m i j i < m i := by
  simpa [replace,Finsupp.single_apply,hj.symm] using
    Nat.sub_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (show 0 < 1 by decide)

theorem replace_inj (hi : i ∈ m.support) (hj : i ≠ j)
    (he : replace m u v = replace m i j) : u = i ∧ v = j := by
  have hu : u = i := by
    by_contra hn
    have hh := replace_smaller hi hj
    rw [← he] at hh
    simp [replace,Finsupp.single_apply,hn] at hh
  subst u
  exact ⟨rfl,Finsupp.single_left_injective one_ne_zero (add_left_cancel he)⟩

theorem differentiate_monomial (T : Square n) (m : Exponent n) :
    fieldMap n T (unitMon m) =
      ∑ i ∈ m.support, ∑ j : Fin n, ((m i:ℂ)*T i j) • unitMon (replace m i j) := by
  change mkDerivation ℂ (fun i ↦ linearForm (T i)) (monomial m 1) = _
  rw [mkDerivation_monomial,one_smul]
  simp only [Finsupp.sum,smul_eq_mul,linearForm,Finset.mul_sum,mul_smul_comm,
    MvPolynomial.X,unitMon,monomial_mul,smul_monomial,replace,mul_one]

theorem replace_entry (T : Square n) (hi : i ∈ m.support) (hj : i ≠ j) :
    MvPolynomial.coeff (replace m i j) (fieldMap n T (unitMon m)) = (m i:ℂ)*T i j := by
  rw [differentiate_monomial,coeff_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [coeff_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [unitMon,coeff_monomial]
    intro v _ hv
    have hh : replace m i v ≠ replace m i j := fun he ↦ hv (replace_inj hi hj he).2
    simp [unitMon,coeff_monomial,hh]
  intro u _ hu
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hh : replace m u v ≠ replace m i j := fun he ↦ hu (replace_inj hi hj he).1
  simp [unitMon,coeff_monomial,hh]

end FiniteHilbert.Terminal.Flow
