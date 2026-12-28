import FiniteHilbert.PencilParameterAction
import FiniteHilbert.QuaternarySymmetry
import FiniteHilbert.QuaternaryOrder
import FiniteHilbert.ScalarInvariant
import FiniteHilbert.ConjugateDual

/-! Stabilizers and fields for both quaternary diagrams. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq FiniteHilbert.Parameters FiniteHilbert.Descent
namespace FiniteHilbert.Segre.Four

def Vertex.scalar : Vertex → ℂ
  | .core _ => 0
  | .moving t => t.val.getD 0

def Vertex.move (σ : ℂ ≃+* ℂ) : Vertex → Vertex
  | .core i => .core i
  | .moving t => .moving (moveParameter σ t)

variable (σ : ℂ ≃+* ℂ) (v : Vertex) (k : Subfield ℂ)

theorem move_diagram : twistOrder σ _ (diagram v) = diagram (v.move σ) := by
  cases v with
  | core i => exact fixed_by _ i
  | moving t => exact move_generic σ t

theorem move_dual : twistOrder σ _ (dualDiagram v) = dualDiagram (v.move σ) := by
  have h := (dual_pair v).conjugate σ
  rw [move_diagram] at h
  exact h.unique (dual_pair _)

theorem Vertex.move_eq : v.move σ = v ↔ σ v.scalar = v.scalar := by
  cases v with
  | core i => simp [move,scalar]
  | moving t => simp [move,scalar,parameter_fixed]

theorem invariant : ScalarInvariant (diagram v) v.scalar := by
  intro σ
  rw [move_diagram,diagram.injective.eq_iff,Vertex.move_eq]

theorem dual_invariant : ScalarInvariant (dualDiagram v) v.scalar := by
  intro σ
  rw [move_dual,dualDiagram.injective.eq_iff,Vertex.move_eq]

theorem moduli_fields :
    moduliField k (diagram v) = (IntermediateField.adjoin k {v.scalar}).toSubfield ∧
    moduliField k (dualDiagram v) = (IntermediateField.adjoin k {v.scalar}).toSubfield :=
  ⟨(invariant v).moduli k,(dual_invariant v).moduli k⟩

theorem counts_over :
    count k (diagram v) = trSize k {v.scalar} ∧ count k (dualDiagram v) = trSize k {v.scalar} :=
  ⟨(invariant v).rank k,(dual_invariant v).rank k⟩

theorem positive_iff :
    (count k (diagram v) = 1 ↔ Transcendental k v.scalar) ∧
    (count k (dualDiagram v) = 1 ↔ Transcendental k v.scalar) :=
  ⟨(invariant v).transcendental k,(dual_invariant v).transcendental k⟩

end FiniteHilbert.Segre.Four
