import FiniteHilbert.OpenFieldModels
import FiniteHilbert.RationalForm

/-!
# Integral and maximal classes on terminal diagrams

The points are always complex isomorphism classes. The ground ring
describes their models, not the equivalence relation.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Descent
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (k : Subfield ℂ) {S : Set (Classes H)}

include h

theorem interior_forms (hi : Infinite (Classes H)) (hs : (interior S).Nonempty) :
    Nonempty ({a : Classes H // a ∈ S ∧ HasForm k a} ≃ k) := by
  obtain ⟨f⟩ := h.open_forms k hi isOpen_interior hs
  obtain ⟨g⟩ := h.open_forms k hi isOpen_univ Set.univ_nonempty
  let X (T : Set (Classes H)) := {a ∈ T | HasForm k a}
  let inc {U V : Set (Classes H)} (hu : U ⊆ V) : X U ↪ X V :=
    ⟨Set.inclusion (fun _ ha ↦ ⟨hu ha.1,ha.2⟩),Set.inclusion_injective _⟩
  exact Function.Embedding.antisymm
    ((inc (Set.subset_univ S)).trans g.toEmbedding)
    (f.symm.toEmbedding.trans (inc interior_subset))

theorem maximal_forms (hi : Infinite (Classes H)) :
    Nonempty ({a : Classes H // IsMax a ∧ HasForm k a} ≃ k) := by
  apply h.interior_forms k hi (S := {a | IsMax a})
  exact (topLevel_nonempty h.has_classes).mono
    (interior_maximal (fun _ ha ↦ topLevel_maximal ha) (topLevel_open H))

theorem integral_dense : Dense {a : Classes H | a ∈ topLevel H ∧ HasForm ℤ a} := by
  simpa only [integral_iff_rational,rational_iff_primeField] using
    h.top_forms_dense (algebraMap ℚ ℂ).fieldRange

theorem integral_card (hi : Infinite (Classes H)) (hs : (interior S).Nonempty) :
    Nonempty ({a : Classes H // a ∈ S ∧ HasForm ℤ a} ≃ ℕ) := by
  let F := (algebraMap ℚ ℂ).fieldRange
  haveI : Countable F := (Set.countable_range (algebraMap ℚ ℂ)).to_subtype
  obtain ⟨f⟩ := h.interior_forms F hi hs
  obtain ⟨g⟩ := nonempty_equiv_of_countable (α := F) (β := ℕ)
  simpa only [integral_iff_rational,rational_iff_primeField] using
    (show Nonempty ({a : Classes H // a ∈ S ∧ HasForm F a} ≃ ℕ) from ⟨f.trans g⟩)

end FiniteHilbert.Terminal.Shape
