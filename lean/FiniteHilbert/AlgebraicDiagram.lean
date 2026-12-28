import FiniteHilbert.DiagramFormulas
import FiniteHilbert.ParameterCounts

/-!
# Algebraic classes form an elementary substructure of the diagram

Morphisms and isomorphism classes are still taken over ℂ. The small
structure consists of classes with a form over the relative algebraic
closure of k. This is a first-order assertion about the entire order
and its labelled Hasse relation, proved by the Tarski–Vaught test.
-/

noncomputable section
open HilbertModality FirstOrder FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable (k : Subfield ℂ) {H : HF} {n : ℕ}

def algebraic (k : Subfield ℂ) (H : HF) : language.Substructure (Classes H) where
  carrier := {a | count k a = 0}
  fun_mem := fun {_} f ↦ Empty.elim f

theorem mem_algebraic (a : Classes H) :
    a ∈ algebraic k H ↔ Descent.HasForm (fieldOf k ∅) a := count_zero k a

theorem algebraic_equiv (H : HF) [Infinite (Classes H)] :
    Nonempty ((algebraic k H) ≃ k) := zero_over k H

section
variable [Countable k]

theorem algebraic_countable (H : HF) : Countable (algebraic k H) :=
  zero_countable k H

theorem algebraic_infinite (H : HF) [Infinite (Classes H)] :
    Nonempty ((algebraic k H) ≃ ℕ) := by
  obtain ⟨e⟩ := algebraic_equiv k H
  exact (nonempty_equiv_of_countable (α := k) (β := ℕ)).map e.trans

end

theorem definable_witness (p : language.BoundedFormula Empty (n+1))
    (x : Fin n → Classes H) (hx : ∀ i, count k (x i) = 0) (a : Classes H)
    (ha : p.Realize default (Fin.snoc x a)) :
    ∃ b : Classes H, count k b = 0 ∧ p.Realize default (Fin.snoc x b) := by
  obtain ⟨B,hb,hB,hs⟩ := parameters_for_tuple x hx
  obtain ⟨b,he,hm⟩ := (fixed_parameters p x hs).algebraic_witness hb hB
    (formula_locus p x) ⟨a,ha⟩
  exact ⟨b,hm,he⟩

theorem elementary (H : HF) : (algebraic k H).IsElementary := by
  apply Language.Substructure.isElementary_of_exists
  intro n p x a ha
  obtain ⟨b,hb,he⟩ := definable_witness k p (Subtype.val ∘ x) (fun i ↦ (x i).property) a ha
  exact ⟨⟨b,hb⟩,he⟩

/-- All first-order formulas, allowing parameters from the small diagram. -/
theorem transfer (p : language.Formula (Fin n)) (x : Fin n → algebraic k H) :
    p.Realize (fun i ↦ (x i).val) ↔ p.Realize x :=
  elementary k H p x

end FiniteHilbert.Diagrams
