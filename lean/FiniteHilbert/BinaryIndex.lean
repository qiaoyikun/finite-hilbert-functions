import FiniteHilbert.OddExtension
import FiniteHilbert.DefinitionIndex
import FiniteHilbert.UnmarkedBounds

/-! The least field degree in either binary diagram divides every
degree of definition. Over an arbitrary base it is the orbit size
or twice that size. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {E : IntermediateField L ℂ} {n : ℕ}

variable {A : Classes (relations d)}

theorem dual_degrees (hd : 2 ≤ d) (k : Subfield ℂ) (A : Classes (relations d)) :
    formDegrees k ((duality hd).dual A) = formDegrees k A := by
  ext m
  exact exists_congr fun E ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ (duality hd).dual_form_iff E.toSubfield A

theorem index_over (hd : 2 ≤ d) (hL : moduliField k A ≤ L) :
    AttainedIndex L A (if HasForm L A then 1 else 2) := by
  split
  · exact HasForm.index ‹_›
  rename_i hn
  obtain ⟨u,rfl⟩ := (relationDiagram hd).onto A
  obtain ⟨E,hE,hle,hr,_⟩ := quadratic hL
  refine ⟨(least_two hn ⟨E,hE,rfl,hr⟩ hle).1,?_⟩
  rintro n ⟨F,hF,rfl,hf⟩
  rw [← even_iff_two_dvd,← Nat.not_odd_iff_even]
  exact fun ho ↦ hn (odd_extension hL hF ho hf).1

theorem index (hd : 2 ≤ d) (hf : (classOrbit k A).Finite) :
    let m := (classOrbit k A).ncard
    let n := if HasForm (moduliField k A) A then m else 2*m
    AttainedIndex k A n ∧ AttainedIndex k ((duality hd).dual A) n := by
  have hi := (index_over hd (A := A) (k := k) le_rfl).scale hf
  rw [mul_ite,mul_one,mul_comm _ 2] at hi
  refine ⟨hi,?_⟩
  constructor
  · rw [dual_degrees hd]
    exact hi.attained
  rw [dual_degrees hd]
  exact hi.divides

end FiniteHilbert.BinaryForms.Ordered
