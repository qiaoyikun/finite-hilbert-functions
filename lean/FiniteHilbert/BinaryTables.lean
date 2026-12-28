import FiniteHilbert.BinaryLaws
import FiniteHilbert.SingleBinaryZ
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sparse integral tables for monic forms, in arbitrary degree
-/

open HilbertModality FiniteHilbert.SingleBinary FiniteHilbert.IntegralTable
namespace FiniteHilbert.BinaryForms

variable {d : ℕ}

def terms (d : ℕ) (z : ℕ → ℤ) : Entry (Index d) :=
  (List.ofFn fun i : Fin d ↦
    term (-(d.choose (i.val+1) : ℤ) * z (i.val+1)) (mixedTop i)).flatten

theorem eval_entries {α V : Type} [AddCommGroup V] [Module ℂ V] (b : α → V)
    (l : List (Entry α)) : eval b l.flatten = (l.map (eval b)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem eval_terms (hd : 2 ≤ d) (z : ℕ → ℤ) :
    eval (relBasis hd) (terms d z) = replacement hd (fun q ↦ z q) := by
  rw [terms,eval_entries,List.map_ofFn,List.sum_ofFn,replacement,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [weight]

def integerTables (d : ℕ) (z : ℕ → ℤ) : IntegralTable × IntegralTable :=
  (SingleBinary.tableZ d (terms d z),ScalarTail.tableZ d d z)

theorem integerTables_correct (hd : 2 ≤ d) (z : ℕ → ℤ) :
    (integerTables d z).1.Represents (atRelation hd (fun q ↦ z q)) ∧
    (integerTables d z).2.Represents (atOutput hd (fun q ↦ z q)) := by
  rw [relation_ofLaw,output_ofLaw]
  exact ⟨SingleBinary.tableZ_correct _ (relBasis hd) _ (eval_terms hd z)
      (relationLocus hd _).property,
    ScalarTail.tableZ_correct (ScalarTail.terminalFrame hd) z _ (fun _ ↦ rfl)
      (outputLocus hd _).property⟩

end FiniteHilbert.BinaryForms
