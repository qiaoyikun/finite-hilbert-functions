import FiniteHilbert.QuadraticShapes
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The generating polynomial of shifted quadratic layers

The two branches give the factors 1 + X^i. A truncated array evaluates
any coefficient without enumerating the shifted shapes.
-/

namespace FiniteHilbert.Monomial.Quadratic
open Finset Polynomial

abbrev Sized (n r : ℕ) := {S : Shapes n // S.val.card = r}

noncomputable def series (n : ℕ) : ℕ[X] :=
  ∑ S : Shapes n, X ^ S.val.card

theorem series_zero : series 0 = 1 := by
  let e : Shapes 0 := ⟨∅,by simp,by simp⟩
  have he (S : Shapes 0) : S = e := by
    apply Subtype.ext
    apply eq_empty_of_forall_notMem
    rintro ⟨i,j⟩ h
    exact (Nat.not_lt_zero j) (S.property.bounds h).2
  rw [series,sum_eq_single_of_mem e (mem_univ _) (fun b _ h ↦ (h (he b)).elim)]
  exact pow_zero X

theorem series_succ (n : ℕ) : series (n+1) = series n * (1 + X ^ (n+1)) := by
  have h := Fintype.sum_equiv (split n) (fun S ↦ (X : ℕ[X]) ^ ((split n) S).val.card)
    (fun T ↦ X ^ T.val.card) (fun _ ↦ rfl)
  rw [Fintype.sum_sum_type] at h
  change (∑ S : Shapes n, (X : ℕ[X]) ^ (shift S).val.card) +
    (∑ S : Shapes n, X ^ (extend S).val.card) = series (n+1) at h
  rw [← h,series,mul_add,mul_one,sum_mul]
  simp only [card_shift,card_extend,pow_add]

theorem product_formula (n : ℕ) : series n = ∏ i ∈ range n, (1 + X ^ (i+1)) := by
  induction n with
  | zero => rw [series_zero,range_zero,prod_empty]
  | succ n ih => rw [series_succ,ih,prod_range_succ]

theorem count_shapes (n r : ℕ) :
    Nat.card (Sized n r) = (series n).coeff r := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,series,finset_sum_coeff]
  simp only [coeff_X_pow,eq_comm (a := r),sum_boole,Nat.cast_id]

def coefficients (r : ℕ) : ℕ → Array ℕ
  | 0 => Array.ofFn fun k : Fin (r+1) ↦ if k.val = 0 then 1 else 0
  | n+1 =>
    let a := coefficients r n
    Array.ofFn fun k : Fin (r+1) ↦
      a[k.val]?.getD 0 + if n+1 ≤ k.val then a[k.val-(n+1)]?.getD 0 else 0

theorem coefficients_correct (r n k : ℕ) (h : k ≤ r) :
    (coefficients r n)[k]?.getD 0 = (series n).coeff k := by
  induction n generalizing k with
  | zero =>
    rw [coefficients,Array.getElem?_ofFn,dif_pos (Nat.lt_succ_of_le h),series_zero,coeff_one]
    rfl
  | succ n ih =>
    rw [coefficients,Array.getElem?_ofFn,dif_pos (Nat.lt_succ_of_le h),series_succ,mul_add,
      mul_one,coeff_add,coeff_mul_X_pow']
    simp only [Option.getD_some,ih k h,ih _ ((Nat.sub_le k (n+1)).trans h)]

def count (n r : ℕ) := (coefficients r n)[r]?.getD 0

theorem count_correct (n r : ℕ) : count n r = Nat.card (Sized n r) :=
  (coefficients_correct r n r le_rfl).trans (count_shapes n r).symm

end FiniteHilbert.Monomial.Quadratic
