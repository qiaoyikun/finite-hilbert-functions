import FiniteHilbert.SplitSubdiagram

/-! Four nested vertex sets. Over the prime field, the second
is also the set of classes having a finite free integral model. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical
open Presentation

variable {H : HF} {d : ℕ} {u v w : Vec d} {x y z : Classes H}
open Parameters Descent
variable {k : Subfield ℂ}
variable (D : Diagram H d) {S : Set (Classes H)}
local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)

def fixedClasses (k : Subfield ℂ) (H : HF) : Set (Classes H) :=
  {a | moduliField k a = k}

theorem models_fixed (k : Subfield ℂ) (H : HF) : models k H ⊆ fixedClasses k H :=
  fun a h ↦ le_antisymm (moduliField_le_of_form le_rfl h) (base_le_moduliField k a)

theorem models_eq_fixed_iff (H : HF) (k : Subfield ℂ) :
    models k H = fixedClasses k H ↔
      ∀ a : Classes H, moduliField k a = k → HasForm k a := by
  constructor
  · intro he a ha
    exact (show a ∈ models k H by rw [he]; exact ha)
  intro h
  exact Set.Subset.antisymm (models_fixed _ _) (fun a ha ↦ h a ha)

theorem fixed_algebraic (k : Subfield ℂ) (H : HF) :
    fixedClasses k H ⊆ {a | count k a = 0} := by
  intro a ha
  change moduliField k a = k at ha
  change count k a = 0
  rw [← code_rank,trSize_zero_iff k (Set.finite_range _)]
  have h := code_mem k a
  rw [ha] at h
  exact h.trans (base_le k ∅)

structure FieldVertices (D : Diagram H d) (k : Subfield ℂ) (S : Set (Classes H)) : Prop where
  split : D.split k ⊆ S
  algebraic : S ⊆ {a | count k a = 0}

theorem relation_vertices (hd : 2 ≤ d) (k : Subfield ℂ) :
    FieldVertices (relationDiagram hd) k (models k (relations d)) :=
  ⟨split_relations hd k,models_algebraic k _⟩

theorem output_vertices (hd : 2 ≤ d) (k : Subfield ℂ) :
    FieldVertices (outputDiagram hd) k (models k (outputs d)) :=
  ⟨split_outputs hd k,models_algebraic k _⟩

variable {D}

theorem FieldVertices.onlySplit (h : FieldVertices D k S) :
    FieldVertices D k (D.split k) :=
  ⟨Set.Subset.rfl,h.split.trans h.algebraic⟩

theorem FieldVertices.allAlgebraic (h : FieldVertices D k S) :
    FieldVertices D k {a | count k a = 0} :=
  ⟨h.split.trans h.algebraic,Set.Subset.rfl⟩

theorem FieldVertices.fixed (h : FieldVertices D k (models k H)) :
    FieldVertices D k (fixedClasses k H) :=
  ⟨h.split.trans (models_fixed k H),fixed_algebraic k H⟩

theorem FieldVertices.integral (h : FieldVertices D ℚ₀ (models ℚ₀ H)) :
    FieldVertices D ℚ₀ {a | HasForm ℤ a} :=
  (integral_models H).symm ▸ h

end FiniteHilbert.BinaryForms
