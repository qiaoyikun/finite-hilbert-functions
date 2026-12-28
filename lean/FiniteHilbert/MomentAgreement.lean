import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! A polynomial cannot agree pointwise with a finite list too often without belonging to it. -/
open Polynomial
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [CharZero K] {n B : ℕ}

theorem agree_on_grid {p : K[X]} {s : Finset K[X]}
    (hp : p.natDegree ≤ n) (hs : ∀ q ∈ s, q.natDegree ≤ n)
    (hB : s.card * n ≤ B)
    (h : ∀ a : ℕ, a ≤ B → ∃ q ∈ s, p.eval (a : K) = q.eval (a : K)) : p ∈ s := by
  let f := ∏ q ∈ s, (p-q)
  have hd : f.natDegree ≤ B := calc
    _ ≤ ∑ _q ∈ s, n := by
      refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
      exact (natDegree_sub_le _ _).trans (max_le hp (hs q hq))
    _ ≤ B := by simpa using hB
  have hz : f = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
      (f := fun i : Fin (B+1) ↦ (i.val : K)) (Nat.cast_injective.comp Fin.val_injective)
    · intro i
      obtain ⟨q,hq,he⟩ := h i.val (Nat.le_of_lt_succ i.isLt)
      unfold f
      rw [eval_prod]
      exact Finset.prod_eq_zero_iff.mpr ⟨q,hq,by rw [eval_sub,he,sub_self]⟩
    · simpa using Nat.lt_succ_of_le hd
  obtain ⟨q,hq,he⟩ := Finset.prod_eq_zero_iff.mp hz
  exact (sub_eq_zero.mp he).symm ▸ hq

end FiniteHilbert.Moments
