import FiniteHilbert.Summary
import FiniteHilbert.PureBoundaries
import FiniteHilbert.LocusDimensions
import FiniteHilbert.Printed

/-! Interpretation of the short query on unmarked algebras. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {H : HF} (r : Row H)

namespace Row
open Presentation

def smallestClass : Classes H := r.iso r.smallest

theorem smallest_le (a : Classes H) : r.smallestClass ≤ a := by
  obtain ⟨i,rfl⟩ := r.iso.surjective a
  exact r.iso.monotone (r.smallest_bot i)

theorem closed_iff (a : Classes H) : ClosedOrbit a ↔ a = r.smallestClass := by
  rw [closedOrbit_iff]
  refine ⟨fun h ↦ (h.eq_of_le (r.smallest_le a)).symm,?_⟩
  rintro rfl
  exact (show IsBot r.smallestClass from r.smallest_le).isMin

theorem smallest_strict (a : Classes H) (ha : a ≠ r.smallestClass) :
    fiberDimension r.smallestClass < fiberDimension a :=
  fiberDimension_strictMono H (lt_of_le_of_ne (r.smallest_le a) (Ne.symm ha))

theorem most_derivations (a : Classes H) (ha : a ≠ r.smallestClass) :
    derivations a < derivations r.smallestClass := by
  have he : derivations r.smallestClass - derivations a =
      fiberDimension a - fiberDimension r.smallestClass := by rw [← derivation_drop,drop_eq]
  have := r.smallest_strict a ha
  omega

end Row

namespace Calculator

theorem summary_extremes :
    (summary r).largest = (display r r.largestClass,dimensionsOf r.largestClass) ∧
    (summary r).closed = (display r r.smallestClass,dimensionsOf r.smallestClass) := by
  simp only [summary,extremeKeys_eq,Row.largestClass,Row.smallestClass,display_iso,
    ← r.dimension_largest,r.dimensions,and_self]

structure Summary.Correct (H : HF) (s : Summary) : Prop where
  classes : Nat.card (Classes H) = s.classes
  covers : coverCount (Classes H) = s.covers
  components : Nat.card (Components H) = s.components
  large : Nat.card (Drops.large H) = s.largeDrops
  lengths : ∀ k, k ∈ s.lengths ↔ HasLength (Classes H) k
  ranked : s.ranked = true ↔ Nonempty (GradeOrder ℕ (Classes H))
  pureLaws : s.ranked = true ↔ ∀ a : Classes H, Moduli.PureLawBoundary a
  pureIdeals : s.ranked = true ↔ ∀ a : Classes H, Moduli.PureIdealBoundary a
  loci : idealDim H (Y H) = natDim s.largest.2.presentation ∧
    lawDim (X H) = natDim s.largest.2.law
  labels : ∃ r : Row H, s.row = rowName r ∧
    ∀ a : Classes H, (display r a = s.closed.1 ↔ ClosedOrbit a) ∧
    (display r a = s.largest.1 ↔ lawDim (orbit a) = lawDim (X H)) ∧
    (ClosedOrbit a → s.closed.2 = dimensionsOf a) ∧
    (lawDim (orbit a) = lawDim (X H) → s.largest.2 = dimensionsOf a)

theorem summary?_isSome (H : HF) :
    (summary? H).isSome ↔ Nonempty (Classes H) ∧ Finite (Classes H) := by
  rw [summary?,Option.isSome_map,row?_isSome,finite_list]

theorem summary?_correct {s : Summary} (h : summary? H = some s) : s.Correct H := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp h
  have hg : (summary r).ranked = true ↔ Nonempty (GradeOrder ℕ (Classes H)) := by
    simp [summary,r.grade_iff,PencilFunction]
  refine ⟨r.counts.vertices,r.counts.covers,r.components,r.large_count,
    fun k ↦ (r.hasLength_iff k).symm,hg,hg.trans r.pure_boundaries.1.symm,
    hg.trans r.pure_boundaries.2.symm,?_,r,rfl,?_⟩
  · rw [(summary_extremes r).1]
    change idealDim H (Y H) = natDim (Presentation.fiberDimension r.largestClass) ∧
      lawDim (X H) = natDim (orbitDimension r.largestClass)
    rw [Presentation.orbit_shift,r.largest_dimension]
    exact r.locus_dimensions
  intro a
  have he : lawDim (orbit a) = lawDim (X H) ↔ a = r.largestClass := by
    simpa only [Presentation.laws_singleton,Set.mem_singleton_iff,eq_comm (a := r.largestClass)]
      using (r.full_dimension_iff {a}).1
  rw [(summary_extremes r).1,(summary_extremes r).2,he,r.closed_iff a]
  exact ⟨(display_injective r).eq_iff,(display_injective r).eq_iff,
    fun h ↦ congrArg dimensionsOf h.symm,fun h ↦ congrArg dimensionsOf h.symm⟩

end Calculator
end FiniteHilbert
