import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-! Comparing products when the factors agree modulo a subideal. -/

namespace FiniteHilbert.ScalarTail

section
variable {R ι : Type*} [CommRing R] {I J : Ideal R} {f g : ι → R}

theorem prod_power (s : Finset ι) (hf : ∀ i, f i ∈ I) :
    (∏ i ∈ s, f i) ∈ I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,pow_succ']
    exact Ideal.mul_mem_mul (hf a) ih

theorem product_difference (s : Finset ι) (hf : ∀ i, f i ∈ I) (hg : ∀ i, g i ∈ I)
    (he : ∀ i, f i - g i ∈ J) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ∈ J * I^(s.card-1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha,
      Nat.add_sub_cancel]
    have h := Ideal.mul_mem_mul ih (hg a)
    rw [mul_assoc,← pow_succ] at h
    have hh := Ideal.mul_mono_right (I := J) (Ideal.pow_le_pow_right (I := I)
      (show s.card ≤ s.card-1+1 by omega)) h
    have hk := add_mem (Ideal.mul_mem_mul (he a) (prod_power s hf)) hh
    convert hk using 1
    ring

end

end FiniteHilbert.ScalarTail
