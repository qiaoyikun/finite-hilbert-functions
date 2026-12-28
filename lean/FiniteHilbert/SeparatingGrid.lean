import FiniteHilbert.MomentAgreement
import Mathlib.Data.Nat.Choose.Basic

/-! One difference per unordered pair bounds the excluded evaluation arguments. -/
open Polynomial
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] {n d s B : ℕ}

theorem differences {E : Finset K[X]} (h : ∀ p ∈ E, p.natDegree ≤ n) :
    ∃ f : K[X], f ≠ 0 ∧ f.natDegree ≤ E.card.choose 2 * n ∧
      ∀ z, f.eval z ≠ 0 → Set.InjOn (eval z) (E : Set K[X]) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp,by simp⟩
  | @insert p E hp ih =>
    have hd := h p (Finset.mem_insert_self _ _)
    have he : ∀ q ∈ E, q.natDegree ≤ n := fun q hq ↦ h q (Finset.mem_insert_of_mem hq)
    obtain ⟨g,hg,hb,hi⟩ := ih he
    let f := ∏ q ∈ E, (p-q)
    have hf : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦
      sub_ne_zero.mpr fun e ↦ hp (e.symm ▸ hq)
    have hr : f.natDegree ≤ E.card * n := calc
      _ ≤ ∑ _q ∈ E, n := by
        refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
        exact (natDegree_sub_le _ _).trans (max_le hd (he q hq))
      _ = _ := by simp
    refine ⟨f*g,mul_ne_zero hf hg,?_,fun z hz ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hp,Nat.choose_succ_succ E.card 1,
        Nat.choose_one_right,add_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add hr hb)
    rw [eval_mul] at hz
    rw [Finset.coe_insert,Set.injOn_insert (show p ∉ (E : Set K[X]) from hp)]
    refine ⟨hi z (right_ne_zero_of_mul hz),?_⟩
    rintro ⟨q,hq,heq⟩
    apply left_ne_zero_of_mul hz
    unfold f
    rw [eval_prod]
    exact Finset.prod_eq_zero_iff.mpr ⟨q,hq,by rw [eval_sub,heq,sub_self]⟩

theorem separating [CharZero K] {E : Finset K[X]} (h : ∀ p ∈ E, p.natDegree ≤ n)
    (hB : E.card.choose 2 * n ≤ B) :
    ∃ a ≤ B, Set.InjOn (eval (a : K)) (E : Set K[X]) := by
  obtain ⟨f,hf,hb,hi⟩ := differences h
  by_contra! he
  apply hf
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
    (f := fun i : Fin (B+1) ↦ (i.val : K)) (Nat.cast_injective.comp Fin.val_injective)
  · intro i
    exact not_not.mp fun hn ↦ he i.val (Nat.le_of_lt_succ i.isLt) (hi _ hn)
  simpa using Nat.lt_succ_of_le (hb.trans hB)

end FiniteHilbert.Moments
