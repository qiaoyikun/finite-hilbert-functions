import FiniteHilbert.FinitePatterns
import FiniteHilbert.InducedDiagram

/-!
# Embedding a finite set in the algebraic diagram

The order is induced on the domain. Covers are read in the full
diagram, so the conclusion also controls intermediate vertices
outside the chosen finite set.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} (k : Subfield ℂ)

theorem embed_finite {S : Set (Classes H)} (hs : S.Finite) :
    ∃ (e : S ↪o algebraic k H) (L : IntermediateField k ℂ), FiniteDimensional k L ∧
      ∀ i, Descent.HasForm L (e i).val ∧ (count k i.val = 0 → (e i).val = i.val) ∧
        orbitDimension (e i).val = orbitDimension i.val ∧
        valencies (e i).val = valencies i.val ∧
        ∀ j, Arrow (e i) (e j) ↔ Arrow i.val j.val := by
  letI := hs.to_subtype
  obtain ⟨y,L,h,hL,ha,hf⟩ := finite_pattern k (fun i : S ↦ i.val)
  let e : S ↪o algebraic k H := OrderEmbedding.ofMapLEIff (fun i ↦ ⟨y i,ha i⟩)
    (fun i j ↦ ((h i).2.2.2 j).1)
  exact ⟨e,L,hL,fun i ↦ ⟨hf i,(h i).1,(h i).2.1,(h i).2.2.1,fun j ↦
    (arrow_iff (e i) (e j)).trans ((h i).2.2.2 j).2⟩⟩

end FiniteHilbert.Diagrams
