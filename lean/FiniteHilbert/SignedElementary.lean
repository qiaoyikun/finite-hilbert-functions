import FiniteHilbert.SignedRemainder
import FiniteHilbert.SharpSample
import FiniteHilbert.SignedFields
import FiniteHilbert.QuarticRemainder
import FiniteHilbert.SignedQuotient

/-!
# Elementary subdiagrams and optimal tests with six named constants
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

open CofiniteDiagram Presentation

open BinaryForms (subdiagram)
variable {S : Set (Classes H)}

theorem elementary_iff : (subdiagram S).IsElementary ↔ S.Infinite ∧ diagram '' six ⊆ S := by
  rw [shape.elementary_iff (by decide),labelled_six]

theorem models_elementary (k : Subfield ℂ) :
    (subdiagram {a : Classes H | Descent.HasForm k a}).IsElementary := by
  rw [shape.models_elementary (by decide)]
  intro a ha
  have he : a ∈ diagram '' six := labelled_six ▸ (show a ∈ (Terminal.Shape.regular H)ᶜ from ha)
  obtain ⟨v,hv,rfl⟩ := he
  rw [hasForm_iff]
  simp only [six,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Vertex.value,zero_mem,one_mem]

theorem named_test {α : Type*} [Finite α] (t : α → subdiagram S)
    (hs : S.Finite) (ht : Set.range (Subtype.val ∘ t) = diagram '' six) (m : ℕ) :
    (∀ p : Diagrams.language.Formula α, Diagrams.depth p ≤ m →
      (p.Realize (Subtype.val ∘ t) ↔ p.Realize t)) ↔ m + 6 ≤ S.ncard := by
  have he : (Terminal.Shape.regular H)ᶜ = Set.range (Subtype.val ∘ t) := labelled_six.trans ht.symm
  rw [shape.sample_iff (by decide) t hs he.le,← he,labelled_count,add_comm]

theorem preimage_four :
    project ⁻¹' (TerminalQuartic.diagram '' TerminalQuartic.four) = diagram '' six := by
  ext a
  obtain ⟨v,rfl⟩ := diagram.surjective a
  cases v <;> simp [project_diagram,forget,TerminalQuartic.four,six,branch_iff]

end FiniteHilbert.BinaryPencil
