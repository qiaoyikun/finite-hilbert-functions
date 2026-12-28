import FiniteHilbert.MarkedPolynomial
import FiniteHilbert.RootCounts

/-! The number of factors at infinity is exactly the degree loss. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

theorem linear_degree (t : ℂ) :
    (1 + C t * X).natDegree + (if t = 0 then 1 else 0) = 1 := by
  by_cases ht : t = 0
  · simp [ht]
  rw [if_neg ht,add_comm 1,← map_one C,natDegree_add_C,natDegree_C_mul ht]
  simp

theorem bound (u : Vec d) (a : ℂ) : (polynomial u a).natDegree ≤ d := by
  apply (natDegree_prod_le _ _).trans
  have h : ∑ _i : Fin d, (1 : ℕ) = d := by simp
  refine (Finset.sum_le_sum ?_).trans h.le
  intro i _
  exact Nat.le.intro (linear_degree _)

theorem degree (u : Vec d) (i : Fin d) :
    (polynomial u (u i)).natDegree + mult u i = d := by
  have hn := nonzero u (u i)
  unfold polynomial at hn ⊢
  rw [natDegree_prod _ _ (Finset.prod_ne_zero_iff.mp hn),mult,block,
    ← Nat.cast_id (Finset.card _),← Finset.sum_boole,← Finset.sum_add_distrib]
  convert Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ ↦ show (1 + C (u j-u i) * X).natDegree + (if u j = u i then 1 else 0) = 1 by
      simpa only [sub_eq_zero] using linear_degree (u j-u i)) using 1
  simp

end FiniteHilbert.BinaryForms.Marked
