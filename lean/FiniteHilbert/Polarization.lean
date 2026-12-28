import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

noncomputable section
namespace FiniteHilbert.ScalarTail

/-!
# Pure powers span every ideal power in characteristic zero

We extract the linear coefficient in a one-variable polynomial after
applying a separating functional. This works without finite dimensionality
or any assumption on the nilpotents of the algebra.
-/

section

open Polynomial
variable (k : Type*) [Field k] [CharZero k]
  {R : Type*} [CommRing R] [Algebra k R] {I J : Ideal R} {n : ℕ} {x y z : R}

/-- Polarization modulo an arbitrary ideal. -/
theorem linear_term (h : ∀ t : k, z * (t • y + x)^(n+1) ∈ J) :
    z*y*x^n ∈ J := by
  by_contra hn
  obtain ⟨L,hL,hJ⟩ := Submodule.exists_le_ker_of_notMem
    (p := J.restrictScalars k) hn
  let a : ℕ → k := fun j ↦ L (z * y^j * x^(n+1-j)) * ((n+1).choose j : k)
  let p : Polynomial k := ∑ j ∈ Finset.range (n+2), C (a j) * Polynomial.X ^ j
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero]
    suffices p.eval t = L (z * (t • y + x)^(n+1)) from
      this.trans (LinearMap.mem_ker.mp (hJ (h t)))
    rw [add_pow,Finset.mul_sum,map_sum]
    unfold p
    rw [eval_finset_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [eval_mul,eval_C,eval_pow,eval_X,smul_pow]
    have he : z * (t ^ j • y ^ j * x ^ (n+1-j) * ↑((n+1).choose j)) =
        (t ^ j * ((n+1).choose j : k)) • (z * y^j * x^(n+1-j)) := by
      simp only [Algebra.smul_def,map_mul,map_natCast]
      ring
    rw [he,map_smul,smul_eq_mul]
    unfold a
    ring
  have ha := congrArg (fun f : Polynomial k ↦ f.coeff 1) hp
  simp only [p,finset_sum_coeff,coeff_C_mul_X_pow,coeff_zero] at ha
  have hz : L (z*y*x^n) * ((n+1 : ℕ) : k) = 0 := by
    simpa [a,Finset.sum_ite_eq,Nat.choose_one_right] using ha
  exact hL ((mul_eq_zero.mp hz).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
include k in
theorem mul_power_mem (h : ∀ x ∈ I, z * x^n ∈ J) {w : R} (hw : w ∈ I^n) :
    z*w ∈ J := by
  induction n generalizing z w with
  | zero =>
    have hz : z ∈ J := by simpa using h 0 I.zero_mem
    exact Ideal.mul_mem_right _ _ hz
  | succ n ih =>
    rw [pow_succ',← smul_eq_mul] at hw
    refine Submodule.smul_induction_on hw ?_ ?_
    · intro y hy u hu
      rw [smul_eq_mul,← mul_assoc]
      refine ih (fun x hx ↦ linear_term k (fun t ↦ h _ ?_)) hu
      exact I.add_mem ((I.restrictScalars k).smul_mem t hy) hx
    intro a b ha hb
    rw [mul_add]
    exact J.add_mem ha hb

include k in
theorem power_le_iff : I^n ≤ J ↔ ∀ x ∈ I, x^n ∈ J := by
  refine ⟨fun h x hx ↦ h (Ideal.pow_mem_pow hx n),?_⟩
  intro h w hw
  simpa only [one_mul] using mul_power_mem k (I := I) (J := J) (z := 1)
    (fun x hx ↦ by simpa only [one_mul] using h x hx) hw

include k in
theorem power_eq_span (I : Ideal R) (n : ℕ) :
    I^n = Ideal.span {v | ∃ x ∈ I, x^n = v} := by
  refine le_antisymm ((power_le_iff k).mpr fun x hx ↦ Ideal.subset_span ⟨x,hx,rfl⟩) ?_
  exact Ideal.span_le.mpr (by rintro _ ⟨x,hx,rfl⟩; exact Ideal.pow_mem_pow hx _)

end

end FiniteHilbert.ScalarTail
