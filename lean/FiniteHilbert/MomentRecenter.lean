import FiniteHilbert.MomentReciprocal
import FiniteHilbert.MarkedDegree

/-! The reciprocal after translation is precisely the affine polynomial of a mark. -/
open Polynomial FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {d j : ℕ}

theorem translated (u : Fin d → ℂ) (z : ℂ) :
    (LongScalar.split u).comp (X + C z) = LongScalar.split (fun i ↦ u i - z) := by
  apply Polynomial.funext
  intro t
  rw [eval_comp,LongScalar.split_eval,LongScalar.split_eval,eval_add,eval_X,eval_C]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

theorem mark_coeff (u : Fin d → ℂ) (z : ℂ) (hj : j ≤ d) :
    ((LongScalar.split u).comp (X + C z)).coeff (d-j) =
      (Marked.polynomial (-u) (-z)).coeff j := by
  rw [translated,← reversed _ hj]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply,neg_sub_neg,← neg_sub (u i),map_neg,neg_mul,sub_eq_add_neg]

end FiniteHilbert.Moments
