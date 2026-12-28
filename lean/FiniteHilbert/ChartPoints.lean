import FiniteHilbert.ChartConjugates
import FiniteHilbert.AuxiliaryChart

/-! One integral parameter gives an auxiliary point outside the support
in each of the finitely many charts. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {E : IntermediateField L ℂ} {n : ℕ}

open Polynomial

theorem choose_points (hd : 2 ≤ d) (hf : (charts L u v).Finite) :
    ∃ n : ℕ, ∃ p : ↥(charts L u v) → ℂ, ∀ t,
      pointed (p t) u ∈ images (pointed n t.val) ∧ ∀ i, p t ≠ u i := by
  letI := hf.fintype
  have h (t : ↥(charts L u v)) := (descent (RingHom.id ℂ) t.val u).mp t.property.1
  choose a b c e hn he using h
  let Q (t : ↥(charts L u v)) := C (e t) + X*C (c t)
  have hp (t : ↥(charts L u v)) : Q t * LongScalar.split t.val ≠ 0 := by
    apply mul_ne_zero _ (LongScalar.split_ne _)
    intro hz
    let i : Fin d := ⟨0,by omega⟩
    apply BinaryForms.denominator_ne (hn t) (he t i)
    simpa only [Q,eval_add,eval_mul,eval_C,eval_X,eval_zero] using
      congrArg (eval (t.val i)) hz
  obtain ⟨n,ha⟩ := Brackets.natural_avoid _ hp
  let p (t : ↥(charts L u v)) := (b t + n*a t)/(e t + n*c t)
  refine ⟨n,p,fun t ↦ ?_⟩
  have ht := ha t
  rw [eval_mul,LongScalar.split_eval] at ht
  have hb : e t + n*c t ≠ 0 := by
    simpa only [Q,eval_add,eval_mul,eval_C,eval_X] using left_ne_zero_of_mul ht
  have hj : pointed (p t) u ∈ images (pointed n t.val) := by
    refine (descent (RingHom.id ℂ) _ _).mpr ⟨_,_,_,_,hn t,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (div_mul_cancel₀ _ hb).symm
    | succ i => simpa using he t i
  refine ⟨hj,fun i hi ↦ ?_⟩
  apply (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) i (Finset.mem_univ _))
  apply sub_eq_zero.mpr
  have h₀ := (images.blocks hj 0 i.succ).mpr (by simpa using hi)
  simpa using h₀

end FiniteHilbert.BinaryForms.Ordered
