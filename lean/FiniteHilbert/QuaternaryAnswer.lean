import FiniteHilbert.QuaternaryRoundTrip
import FiniteHilbert.GramRationalColumns

/-! A successful query gives the two input tables and the two canonical tables. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {A B : Gram ℚ} {x : Classes [1,4,2]} {l : Label}

structure Answer where
  label : Label
  output : IntegralTable
  relation : IntegralTable

def answer (A B : Gram ℚ) : Option Answer :=
  let C := inputColumns A B
  C.relationTable?.map fun T ↦ ⟨decode A B,C.outputTable,T⟩

theorem answer_exists :
    (answer A B).isSome ↔ Function.Surjective (complexify A B) := by
  rw [answer,Option.isSome_map,input_pivots]

theorem answer_label : (answer A B).map Answer.label = classify A B := by
  have h := input_pivots A B
  rw [complexify,← independent overC A B overC_injective] at h
  dsimp only [answer,classify]
  cases e : (inputColumns A B).relationTable? with
  | some T =>
    rw [if_pos (h.mp (by rw [e]; rfl))]
    rfl
  | none =>
    rw [if_neg (fun r ↦ by simpa [e] using h.mpr r)]
    rfl

theorem answer_iff :
    (∃ z, answer A B = some z ∧ z.label = l) ↔
      law (complexify A B) ∈ orbit (diagram l.vertex) := by
  rw [← classify_iff,← answer_label,Option.map_eq_some_iff]

theorem answer_correct {z : Answer} (e : answer A B = some z) :
    law (complexify A B) ∈ orbit (diagram z.label.vertex) ∧
      z.output.Represents (diagram z.label.vertex) ∧
      z.relation.Represents (dualDiagram z.label.vertex) ∧
      z.label.outputTable.Represents (diagram z.label.vertex) ∧
      z.label.relationTable.Represents (dualDiagram z.label.vertex) := by
  have h := answer_iff.mp (show ∃ v, answer A B = some v ∧ v.label = z.label from ⟨z,e,rfl⟩)
  obtain ⟨T,ht,hr⟩ := (input_writes A B).relation_correct h (dual_pair _)
  have hz : (⟨decode A B,(inputColumns A B).outputTable,T⟩ : Answer) = z := by
    rw [answer,ht] at e
    exact Option.some.inj e
  subst z
  exact ⟨h,(input_writes A B).output_correct h,hr,Label.output_correct _,Label.relation_correct _⟩

end FiniteHilbert.Segre.Four.Probe
