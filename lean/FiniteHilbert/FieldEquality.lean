import FiniteHilbert.DegreeDescent
import FiniteHilbert.FieldVertices

/-! Equality of the two nested vertex sets is stronger than an
abstract isomorphism of their labelled Hasse diagrams. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}

theorem relation_sets_equal (hd : 2 ≤ d) (hk : k ≤ realBase) :
    models k (relations d) = fixedClasses k (relations d) ↔ d ≤ 5 ∨ Odd d := by
  rw [models_eq_fixed_iff]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨u,_,hf,hr,_⟩ := Ordered.even_counterexample hd hn.1 (Nat.not_odd_iff_even.mp hn.2)
    exact hr ((fieldRange_iff ℝ).mpr ((h _ (hf k hk).moduli).mono hk))
  intro h a ha
  have hm := (Ordered.relations_descend_iff hd hk).mpr h a
  rwa [ha] at hm

theorem output_sets_equal (hd : 2 ≤ d) (hk : k ≤ realBase) :
    models k (outputs d) = fixedClasses k (outputs d) ↔ d ≤ 5 ∨ Odd d := by
  rw [← relation_sets_equal hd hk,models_eq_fixed_iff,models_eq_fixed_iff]
  constructor
  · intro h a ha
    exact ((duality hd).dual_form_iff _ a).mp (h _ ((moduli_eq hd k a).trans ha))
  intro h b
  obtain ⟨a,rfl⟩ := (duality hd).dualEquiv.surjective b
  change moduliField k ((duality hd).dual a) = k → HasForm k ((duality hd).dual a)
  rw [moduli_eq hd,(duality hd).dual_form_iff]
  exact h _

end FiniteHilbert.BinaryForms
