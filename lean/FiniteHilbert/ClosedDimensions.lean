import FiniteHilbert.DimensionData
import FiniteHilbert.ClosedCalculator
import FiniteHilbert.WordDimension

/-! Closed orbits with their standard monomials and both orbit dimensions. -/

open HilbertModality
namespace FiniteHilbert.Calculator
open Monomial Monomial.Enumerate

private abbrev wordsLE {n : ℕ} (a b : Finset (Monomial.Word n)) :=
  standardWords a ≤ standardWords b

local instance {n : ℕ} : IsTrans _ (wordsLE (n := n)) :=
  ⟨fun _ _ _ ↦ le_trans⟩

local instance {n : ℕ} : IsAntisymm _ (wordsLE (n := n)) :=
  ⟨fun _ _ h k ↦ standardWords_injective (le_antisymm h k)⟩

local instance {n : ℕ} : IsTotal _ (wordsLE (n := n)) :=
  ⟨fun _ _ ↦ le_total _ _⟩

def orderedSets (H : HF) : List (Finset (Monomial.Word (embDim H))) :=
  (diagrams H).sort wordsLE

theorem mem_orderedSets {H : HF} {D : Finset (Monomial.Word (embDim H))} :
    D ∈ orderedSets H ↔ D ∈ diagrams H :=
  Finset.mem_sort wordsLE

theorem orderedSets_map (H : HF) : (orderedSets H).map standardWords = closedList H := by
  have h := Finset.map_sort wordsLE (· ≤ ·)
    (⟨standardWords,standardWords_injective⟩ : Finset (Monomial.Word (embDim H)) ↪ StandardWords)
    (diagrams H) (fun _ _ _ _ ↦ Iff.rfl)
  rw [Finset.map_eq_image] at h
  exact h

def closedDimensions (H : HF) : List (StandardWords × Dimensions) :=
  (orderedSets H).map fun D ↦ (standardWords D,dimensionData H (obstructions D).card)

theorem closedDimensions_fst (H : HF) :
    (closedDimensions H).map Prod.fst = closedList H := by
  rw [closedDimensions,List.map_map]
  exact orderedSets_map H

theorem closedDimensions_correct (H : HF) :
    (closedDimensions H).map Prod.fst = closedList H ∧
    ∀ p, p ∈ closedDimensions H ↔ ∃ a : Monomial.Closed H,
      p = (standardWords (closedDiagram H a).val,dimensionsOf a.val) := by
  refine ⟨closedDimensions_fst _,fun p ↦ ?_⟩
  rw [closedDimensions,List.mem_map]
  constructor
  · rintro ⟨D,hD,rfl⟩
    let s : ↥(diagrams H) := ⟨D,mem_orderedSets.mp hD⟩
    refine ⟨classify H s,Prod.ext ?_ (dimensionData_spec _ (classify_dim s))⟩
    exact congrArg (fun t : ↥(diagrams H) ↦ standardWords t.val)
      ((classify H).symm_apply_apply s).symm
  rintro ⟨a,rfl⟩
  refine ⟨(closedDiagram H a).val,mem_orderedSets.mpr ((classify H).symm a).property,?_⟩
  rw [dimensionData_spec a.val (closed_dimension a)]

end FiniteHilbert.Calculator
