import FiniteHilbert.SignedDiagram
import FiniteHilbert.TerminalInput
import FiniteHilbert.TerminalOrbitBound
import FiniteHilbert.DimensionBound
import FiniteHilbert.DimensionData
import FiniteHilbert.UniformSteps

/-!
# The three ranks and both orbit dimensions
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

open Presentation

theorem shape : Terminal.Shape H 2 :=
  Terminal.Query.shape_of_valid (n := 2) (d := 3) (q := 2) (by decide)

theorem along {v w : Vertex} (hne : v ≠ Vertex.pure) (h : v < w) :
    fiberDimension (diagram Vertex.pure) = 1 ∧ fiberDimension (diagram v) = 2 ∧
    fiberDimension (diagram w) = 3 := by
  have h₀ : 1 ≤ fiberDimension (diagram Vertex.pure) :=
    (lower_bound (diagram Vertex.pure) (by decide)).1
  have h₁ := fiberDimension_strictMono H
    (diagram.strictMono (show Vertex.pure < v from
      lt_of_le_of_ne ((below_iff).mpr (.inr (.inl rfl))) (Ne.symm hne)))
  have h₂ := fiberDimension_strictMono H (diagram.strictMono h)
  have h₃ : fiberDimension (diagram w) ≤ 3 := shape.projective_bound _
  omega

theorem dimensions (v : Vertex) : fiberDimension (diagram v) = 1 + level v := by
  have h (t : Option ℂ) := along (show triple ≠ Vertex.pure by simp)
    (show triple < regular t by simp [lt_iff_le_not_ge,below_iff,Below])
  cases v with
  | pure => exact (h none).1
  | triple => exact (h none).2.1
  | plus => exact (along (show plus ≠ Vertex.pure by simp)
      (show plus < regular (some 1) by simp [lt_iff_le_not_ge,below_iff,Below])).2.1
  | minus => exact (along (show minus ≠ Vertex.pure by simp)
      (show minus < regular (some (-1)) by simp [lt_iff_le_not_ge,below_iff,Below])).2.1
  | regular t => exact (h t).2.2

theorem law_dimensions (v : Vertex) :
    orbitDimension (diagram v) = 36 + level v ∧ derivations (diagram v) = 13 - level v := by
  have he := Calculator.dimensionData_spec _ (dimensions v)
  have h : radicalDim H = 7 := rfl
  have h' : embDim H = 2 := rfl
  simp only [Calculator.dimensionData,Calculator.dimensionsOf,Calculator.Dimensions.mk.injEq,
    h,h'] at he
  have hb : level v ≤ 2 := by cases v <;> simp [level]
  omega

theorem unit_steps :
    UnitSteps (fiberDimension (H := H)) ∧ UnitSteps (orbitDimension (H := H)) :=
  dimensions_of_shift diagram (fun _ _ h ↦ (edge_iff.mpr h).2) 1 dimensions

end FiniteHilbert.BinaryPencil
