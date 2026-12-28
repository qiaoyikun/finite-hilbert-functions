import FiniteHilbert.PowerSumIdentity
import FiniteHilbert.LongScalarRoots
import Mathlib.Algebra.Polynomial.Reverse

/-! The characteristic product is the reversal of the monic polynomial. -/
open Polynomial
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {d n j : ℕ} {u : Fin d → ℂ}

theorem reflect_prod (a : Fin d → K) (s : Finset (Fin d)) :
    reflect s.card (∏ i ∈ s, (X - C (a i))) = ∏ i ∈ s, (1 - C (a i) * X) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    have hs : (∏ j ∈ s, (X - C (a j))).natDegree ≤ s.card := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
      simp
    have hx : reflect 1 (X : K[X]) = 1 := by
      simpa only [pow_one,revAt_le le_rfl,Nat.sub_self,pow_zero] using
        (reflect_monomial (R := K) 1 1)
    rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,Finset.prod_insert hi,
      Nat.add_comm,reflect_mul _ _ (natDegree_X_sub_C _).le hs,ih,
      reflect_sub,hx,reflect_C,pow_one]

theorem reflect_split (u : Fin d → ℂ) :
    reflect d (LongScalar.split u) = characteristic u := by
  simpa only [Finset.card_univ,Fintype.card_fin] using reflect_prod u Finset.univ

theorem reversed (u : Fin d → ℂ) (hj : j ≤ d) :
    (characteristic u).coeff j = (LongScalar.split u).coeff (d-j) := by
  rw [← reflect_split,coeff_reflect,revAt_le hj]

end FiniteHilbert.Moments
