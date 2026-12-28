import FiniteHilbert.QuaternaryTables
import FiniteHilbert.PolarInteger

/-! The fixed classes are integral. All fields of definition of either class are explicit. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq FiniteHilbert.Parameters FiniteHilbert.Descent
namespace FiniteHilbert.Segre.Four

variable (k : Subfield ℂ) (v : Vertex)

theorem fixed_models (i : Fin 21) :
    HasForm ℤ (fixed i) ∧ HasForm ℤ (dualDiagram (.core i)) :=
  (Label.core i).integral

theorem output_form_iff : HasForm k (diagram v) ↔ v.scalar ∈ k := by
  refine ⟨required k v,?_⟩
  cases v with
  | core i => exact fun _ ↦ (fixed_models i).1.extend k
  | moving t => exact (moving_form k t).mpr

theorem relation_form_iff : HasForm k (dualDiagram v) ↔ v.scalar ∈ k :=
  ((dual_pair v).form_iff k).symm.trans (output_form_iff k v)

theorem descends :
    HasForm (moduliField k (diagram v)) (diagram v) ∧
      HasForm (moduliField k (dualDiagram v)) (dualDiagram v) :=
  ⟨(output_form_iff _ _).mpr ((invariant v).mem k),
    (relation_form_iff _ _).mpr ((dual_invariant v).mem k)⟩

theorem output_integral_iff :
    HasForm ℤ (diagram v) ↔ v.scalar ∈ (⊥ : Subfield ℂ) := by
  refine ⟨fun h ↦ required _ v (h.extend _),fun h ↦ ?_⟩
  obtain ⟨l,rfl⟩ := (label_iff _).mpr h
  exact l.integral.1

theorem relation_integral_iff :
    HasForm ℤ (dualDiagram v) ↔ v.scalar ∈ (⊥ : Subfield ℂ) :=
  (dual_pair v).integral_iff.symm.trans (output_integral_iff v)

end FiniteHilbert.Segre.Four
