import HilbertModality.ScalarLayer
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# A principal layer in arbitrary residue characteristic

If a positive power of any ideal of a local ring is principal and the next
power is nonzero, a single element generates every power from then
on by its corresponding power. No Noetherian hypothesis is needed.
-/

open IsLocalRing HilbertModality.Binary.Scalar
namespace FiniteHilbert.PrincipalLayer

variable {R : Type*} [CommRing R] [IsLocalRing R] {I J : Ideal R} {d : ℕ}

/-- A proper subideal of a principal ideal is contained in the
product of that ideal with the maximal ideal. -/
theorem eq_of_not_le (hp : I.IsPrincipal) (hj : J ≤ I)
    (h : ¬ J ≤ maximalIdeal R * I) : I = J := by
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff I).mp hp
  change I = Ideal.span {a} at ha
  rw [ha] at hj h ⊢
  refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr ?_) hj
  by_contra hn
  apply h
  intro b hb
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp (hj hb)
  rw [mul_comm a c] at hb ⊢
  by_cases hc : c ∈ maximalIdeal R
  · exact Ideal.mul_mem_mul hc (Ideal.subset_span (Set.mem_singleton a))
  exact (hn ((J.unit_mul_mem_iff_mem (notMem_maximalIdeal.mp hc)).mp hb)).elim

/-- Replace one factor of I at a time by J. -/
theorem replace_factors (hp : (I^d).IsPrincipal) (hj : J ≤ I)
    (h : ¬ J * I^d ≤ maximalIdeal R * I^(d+1)) :
    ∀ i ≤ d, J^i * I^(d-i) = I^d := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have he := ih (by omega)
    refine (eq_of_not_le hp ?_ ?_).symm
    · have hm := Ideal.mul_mono (pow_le_pow_left' hj (i+1)) (le_refl (I^(d-(i+1))))
      rwa [← pow_add,Nat.add_sub_of_le hi] at hm
    intro hu
    apply h
    calc J * I^d = J * (J^i * I^(d-i)) := congrArg (J * ·) he.symm
         _ = (J^(i+1) * I^(d-(i+1))) * I := by
           rw [← mul_assoc,← pow_succ',mul_assoc,← pow_succ,
             show d-(i+1)+1 = d-i by omega]
         _ ≤ (maximalIdeal R * I^d) * I := Ideal.mul_mono hu le_rfl
         _ = _ := by rw [mul_assoc,pow_succ]

theorem powers_of_test (hd : 1 ≤ d) (hp : (I^d).IsPrincipal)
    {x : R} (hx : x ∈ I) (h : ¬ Ideal.span {x} * I^d ≤ maximalIdeal R * I^(d+1)) :
    ∀ i, d ≤ i → I^i = Ideal.span {x^i} := by
  have hj := (Ideal.span_singleton_le_iff_mem I).mpr hx
  have he := replace_factors hp hj h d le_rfl
  rw [Nat.sub_self,pow_zero,mul_one] at he
  intro i hi
  rw [← Ideal.span_singleton_pow]
  exact ideal_powers_eq_of_eq hd hj he.symm i hi

/-- A generator of a nonzero principal product can be chosen with a first factor in I. -/
theorem first_factor (hd : 1 ≤ d) (hp : (I^d).IsPrincipal) (hn : I^d ≠ ⊥) :
    ∃ x ∈ I, Ideal.span {x} * I^(d-1) = I^d := by
  have he : ∃ x ∈ I, ¬ Ideal.span {x} * I^(d-1) ≤ maximalIdeal R * I^d := by
    by_contra! hh
    apply hn
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _ hp.fg _
      (maximalIdeal_le_jacobson _)
    change I^d ≤ maximalIdeal R * I^d
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    exact Ideal.mul_le.mpr fun x hx ↦ Ideal.span_singleton_mul_le_iff.mp (hh x hx)
  obtain ⟨x,hx,he⟩ := he
  refine ⟨x,hx,(eq_of_not_le hp ?_ he).symm⟩
  have h := Ideal.mul_mono ((Ideal.span_singleton_le_iff_mem _).mpr hx) (le_refl (I^(d-1)))
  rwa [← pow_succ',Nat.sub_add_cancel hd] at h

/-- The same element works in all degrees, for an arbitrary ideal. -/
theorem ideal_generator (hd : 1 ≤ d) (hp : (I^d).IsPrincipal) (hn : I^(d+1) ≠ ⊥) :
    ∃ x ∈ I, ∀ i, d ≤ i → I^i = Ideal.span {x^i} := by
  have hn' : I^d ≠ ⊥ := fun h ↦
    hn (eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_succ d)).trans h.le))
  obtain ⟨x,hx,he⟩ := first_factor hd hp hn'
  have hs : Ideal.span {x} * I^d = I^(d+1) := by
    rw [pow_succ I d,← he, mul_assoc,← pow_succ,Nat.sub_add_cancel hd,he]
  have hf : (I^(d+1)).IsPrincipal := by
    obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp hp
    change I^d = Ideal.span {a} at ha
    rw [← hs,ha,Ideal.span_singleton_mul_span_singleton]
    exact (Submodule.isPrincipal_iff _).mpr ⟨x*a,rfl⟩
  refine ⟨x,hx,powers_of_test hd hp hx ?_⟩
  rw [hs]
  exact fun hh ↦ hn (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R)
    _ hf.fg hh (maximalIdeal_le_jacobson _))

/-- One element works simultaneously from the given degree onwards. -/
theorem local_generator (hd : 1 ≤ d) (hp : (maximalIdeal R ^ d).IsPrincipal)
    (hn : maximalIdeal R ^ (d+1) ≠ ⊥) :
    ∃ x ∈ maximalIdeal R, ∀ i, d ≤ i → maximalIdeal R ^ i = Ideal.span {x^i} :=
  ideal_generator hd hp hn

end FiniteHilbert.PrincipalLayer
