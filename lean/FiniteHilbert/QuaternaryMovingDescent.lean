import FiniteHilbert.QuaternaryRational
import FiniteHilbert.PolarDescent

/-! Galois fixation and actual descent in the simple family and its polar. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq FiniteHilbert.Parameters FiniteHilbert.Descent
namespace FiniteHilbert.Segre.Four

variable (k : Subfield ℂ)

theorem dual_moving_form (t : Parameter) :
    HasForm k (dualDiagram (.moving t)) ↔ t.val.getD 0 ∈ k :=
  ((dual_pair (.moving t)).form_iff k).symm.trans (moving_form k t)

theorem moving_descent (t : Parameter) :
    HasForm (moduliField k (generic t)) (generic t) ∧
      HasForm (moduliField k (dualDiagram (.moving t))) (dualDiagram (.moving t)) :=
  ⟨(moving_form _ t).mpr ((invariant (.moving t)).mem k),
    (dual_moving_form _ t).mpr ((dual_invariant (.moving t)).mem k)⟩

theorem fixed_fields (i : Fin 21) :
    moduliField k (fixed i) = k ∧ moduliField k (dualDiagram (.core i)) = k := by
  obtain ⟨h,h'⟩ := moduli_fields (.core i) k
  have he : (IntermediateField.adjoin k {(Vertex.core i).scalar}).toSubfield = k := by
    have ha : IntermediateField.adjoin k {(Vertex.core i).scalar} = ⊥ := by
      apply bot_unique
      rw [IntermediateField.adjoin_le_iff]
      exact Set.singleton_subset_iff.mpr (zero_mem _)
    rw [ha]
    ext z
    rw [IntermediateField.mem_toSubfield,IntermediateField.mem_bot]
    constructor
    · rintro ⟨v,rfl⟩
      exact v.property
    exact fun hv ↦ ⟨⟨z,hv⟩,rfl⟩
  exact ⟨h.trans he,h'.trans he⟩

end FiniteHilbert.Segre.Four
