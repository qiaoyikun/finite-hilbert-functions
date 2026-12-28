import FiniteHilbert.PrimeDegrees
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! All positive degrees occur over the prime field, by Eisenstein at two. -/
noncomputable section
namespace FiniteHilbert.Parameters
open Polynomial


theorem two_coefficients {n : ℕ} (hn : 0 < n) :
    let f : ℤ[X] := X^n - C 2
    let P := Ideal.span ({2} : Set ℤ)
    f.leadingCoeff ∉ P ∧ (∀ j : ℕ, (j : WithBot ℕ) < f.degree → f.coeff j ∈ P) ∧
      0 < f.degree ∧ f.coeff 0 ∉ P^2 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [(monic_X_pow_sub_C (2 : ℤ) hn.ne').leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro j hj
    rw [coe_lt_degree,natDegree_X_pow_sub_C] at hj
    rw [Ideal.mem_span_singleton,coeff_sub,coeff_X_pow,if_neg hj.ne,coeff_C]
    split <;> decide
  · rw [← natDegree_pos_iff_degree_pos,natDegree_X_pow_sub_C]
    exact hn
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,coeff_sub,coeff_X_pow,if_neg hn.ne,
    coeff_C_zero]
  decide

theorem two_irreducible {n : ℕ} (hn : 0 < n) :
    Irreducible ((X : ℤ[X])^n - C 2) := by
  obtain ⟨hl,hc,hd,h0⟩ := two_coefficients hn
  have hp : (Ideal.span ({2} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  exact irreducible_of_eisenstein_criterion hp hl hc hd h0
    (monic_X_pow_sub_C _ hn.ne').isPrimitive

theorem rational_degree {n : ℕ} (hn : 0 < n) :
    HasDegree (algebraMap ℚ ℂ).fieldRange n := by
  let f : ℤ[X] := X^n - C 2
  have hm : f.Monic := monic_X_pow_sub_C _ hn.ne'
  have hir := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
    (two_irreducible hn)
  exact hasDegree_of_irreducible (hm.map _) hir ((hm.natDegree_map _).trans natDegree_X_pow_sub_C)

end FiniteHilbert.Parameters
