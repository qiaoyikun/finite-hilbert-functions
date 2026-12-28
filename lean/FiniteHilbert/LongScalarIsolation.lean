import FiniteHilbert.LongScalarTargets
import FiniteHilbert.LongScalarArcs

/-!
# Isolating one multiplicity block

Remove the common power of the parameter before taking the limit.
Every remaining factor is polynomial even at the special point.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}
open Polynomial Filter

open scoped Classical

def factorAt (a b t : ℂ) : ℂ[X] :=
  if b=a then Polynomial.X else C (a-b)+C t*Polynomial.X

def isolate (u : Vec r) (i : Fin r) (t : ℂ) : ℂ[X] :=
  ∏ j, factorAt (u i) (u j) t

theorem isolate_degree (u : Vec r) (i : Fin r) (t : ℂ) :
    (isolate u i t).natDegree ≤ r := by
  refine (natDegree_prod_le _ _).trans ?_
  have h (j : Fin r) : (factorAt (u i) (u j) t).natDegree ≤ 1 := by
    unfold factorAt
    split
    · simp
    exact natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simp))
  exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j)).trans (by simp)

theorem isolate_curve (u : Vec r) (i : Fin r) (z : ℂ) :
    ScalarCurve (fun t ↦ (isolate u i t).eval z) := by
  simp only [isolate,eval_prod]
  apply prod_curve (f := fun j t ↦ (factorAt (u i) (u j) t).eval z)
  intro j
  by_cases hj : u j = u i
  · simp only [factorAt,hj,if_true]
    exact ScalarCurve.const _
  simp only [factorAt,hj,if_false,eval_add,eval_mul,eval_C,eval_X]
  exact (ScalarCurve.const _).add (ScalarCurve.param.mul (ScalarCurve.const _))

theorem isolate_move (u : Vec r) (i : Fin r) (t z : ℂ) :
    (split u).eval (u i+t*z) = t^(mult u i) * (isolate u i t).eval z := by
  rw [split_eval,isolate,eval_prod,mult,BinaryForms.block,← Finset.prod_const,
    Finset.prod_filter,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  unfold factorAt
  split <;> simp_all
  ring

theorem isolate_limit (u : Vec r) (i : Fin r) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, (isolate u i 0).eval z = c*z^(mult u i) := by
  refine ⟨∏ j : Fin r, if u j = u i then 1 else u i-u j,?_,?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    split_ifs with h
    · exact one_ne_zero
    exact sub_ne_zero.mpr (Ne.symm h)
  intro z
  rw [isolate,eval_prod,mult,BinaryForms.block,← Finset.prod_const,Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by unfold factorAt; split <;> simp

theorem isolate_le (hd : 2 ≤ d) (hl : d < e) (hr : r ≤ d-2) (u : Vec r) (i : Fin r) :
    monoClass hd hl.le (mult u i) ≤ algebra hd hl.le u := by
  have hf (t) := (isolate_degree u i t).trans hr
  have h : atPolynomial hd hl.le (isolate u i 0) ≤ algebra hd hl.le u := by
    apply arc hd hl.le hf (isolate_curve u i)
    intro t ht
    exact (atPolynomial_eq hd hl (hf t) (by simpa using hr)).mpr
      ⟨u i,t,_,ht,pow_ne_zero _ ht,isolate_move u i t⟩
  obtain ⟨c,hc,he⟩ := isolate_limit u i
  have ha : monoClass hd hl.le (mult u i) = atPolynomial hd hl.le (isolate u i 0) :=
    (atPolynomial_eq hd hl (by simpa using (mult_le u i).trans hr) (hf 0)).mpr
      ⟨0,1,c,one_ne_zero,hc,fun z ↦ by simp [he,split_eval]⟩
  exact ha.le.trans h

end FiniteHilbert.LongScalar
