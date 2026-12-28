import FiniteHilbert.MarkTuples
import FiniteHilbert.MarkDegree

/-! The field required to specify several normalized markings at once.
The generators and the divisibility statement also work with repetitions. -/
noncomputable section
open HilbertModality hiding X
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments
open Parameters Descent
open scoped Classical
variable {d t m n : ℕ} {u : Vec d} {i j : Fin d} {z a b : ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d} {σ : ℂ ≃+* ℂ}
variable {ι : Type} {w : ι → Fin (d+1)} {x y : ι → ℂ}

variable (ht : Separates u t) (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
  (r : ι → Fin d)

include ht hL

theorem tuple_le {E : IntermediateField L ℂ} :
    IntermediateField.adjoin L (Set.range (sample u t ∘ r)) ≤ E ↔
      ∀ i, Set.range (Marked.vector u (r i)) ⊆ E := by
  rw [IntermediateField.adjoin_le_iff,Set.range_subset_iff]
  apply forall_congr'
  intro i
  change sample u t (r i) ∈ E ↔ _
  rw [← IntermediateField.adjoin_simple_le_iff,marked_adjoin ht hL,
    IntermediateField.adjoin_le_iff]

theorem tuple_adjoin :
    IntermediateField.adjoin L (Set.range (sample u t ∘ r)) =
      IntermediateField.adjoin L (⋃ i, Set.range (Marked.vector u (r i))) := by
  apply le_antisymm
  · rw [tuple_le ht hL,← Set.iUnion_subset_iff]
    exact IntermediateField.subset_adjoin _ _
  rw [IntermediateField.adjoin_le_iff,Set.iUnion_subset_iff,← tuple_le ht hL]

theorem tuple_divides {E : IntermediateField L ℂ}
    (he : ∀ i, Set.range (Marked.vector u (r i)) ⊆ E) :
    Module.finrank L (IntermediateField.adjoin L (Set.range (sample u t ∘ r))) ∣
      Module.finrank L E :=
  IntermediateField.finrank_dvd_of_le_right ((tuple_le ht hL r).mpr he)

theorem tuple_models [Nonempty ι] :
    let E := IntermediateField.adjoin L (Set.range (sample u t ∘ r))
    (∀ i, Set.range (Marked.vector u (r i)) ⊆ E) ∧
      HasForm E ((relationDiagram hd).map u) ∧ HasForm E ((outputDiagram hd).map u) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have he := (tuple_le ht hL r).mp le_rfl
  exact ⟨he,Marked.models hd u (r i) _ (he i)⟩

variable [Finite ι]

theorem tuple_finite (hx : x ∈ markedRoots u t w) :
    FiniteDimensional L (IntermediateField.adjoin L (Set.range x)) :=
  conjugates_finite_extension ((markedRoots_finite ht w).subset (markedRoots_subset hL hx))

theorem tuple_bound (hx : x ∈ markedRoots u t w) :
    Module.finrank L (IntermediateField.adjoin L (Set.range x)) ≤
      ∏ m : Fin (d+1), (level u t m.val).card.descFactorial (Nat.card {i // w i = m}) := by
  have hf := markedRoots_finite ht w
  have hs := markedRoots_subset hL hx
  rw [conjugates_degree (hf.subset hs),← markedRoots_card ht w]
  exact Set.ncard_le_ncard hs hf

theorem tuple_degree (hu : IndependentSupport k u) (hK : L ≤ coefficientField k u)
    (hx : x ∈ markedRoots u t w) :
    Module.finrank L (IntermediateField.adjoin L (Set.range x)) =
      ∏ m : Fin (d+1), (level u t m.val).card.descFactorial (Nat.card {i // w i = m}) := by
  have he := markedRoots_orbit hu ht hL hK hx
  rw [conjugates_degree (he.symm ▸ markedRoots_finite ht w),he,markedRoots_card ht w]

end FiniteHilbert.Moments
