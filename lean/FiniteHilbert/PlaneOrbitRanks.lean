import FiniteHilbert.PlaneMonomialRanks
import FiniteHilbert.PlaneCut
import FiniteHilbert.PlaneLowArcs
import FiniteHilbert.PlaneHighArcs
import FiniteHilbert.TerminalOrbitBound
import FiniteHilbert.TerminalModality
import FiniteHilbert.DimensionData

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open Vertex
variable {u v w : Vertex}

def rank : Vertex → ℕ
  | .pure => 2
  | .double => 4
  | .concurrent => 5
  | .triangle | .tangent => 6
  | .secant | .cusp => 7
  | .regular _ => 8

def level : Vertex → ℕ
  | .pure => 0
  | .double => 1
  | .concurrent => 2
  | .triangle | .tangent => 3
  | .secant | .cusp => 4
  | .regular _ => 5

theorem jump (h : algebra v ≤ algebra u) (hn : v ≠ u) :
    fiberDimension (algebra v) < fiberDimension (algebra u) :=
  fiberDimension_strictMono relH (lt_of_le_of_ne h (algebra_injective.ne hn))

theorem along (t : Option ℂ) :
    fiberDimension (algebra .concurrent) = 5 ∧
    fiberDimension (algebra .tangent) = 6 ∧
    fiberDimension (algebra .cusp) = 7 ∧
    fiberDimension (algebra (.regular t)) = 8 := by
  have h₁ := jump double_le_concurrent (by simp)
  have h₂ := jump concurrent_le_tangent (by simp)
  have h₃ := jump tangent_le_cusp (by simp)
  have h₄ := jump (cusp_le_regular t) (by simp)
  have hu : fiberDimension (algebra (.regular t)) ≤ 8 := relShape.projective_bound _
  have := dim_double
  omega

theorem dim_secant : fiberDimension (algebra .secant) = 7 := by
  have h₁ := jump triangle_le_secant (by simp)
  have h₂ := jump secant_le_node (by simp [node])
  have hu : fiberDimension (algebra node) ≤ 8 := relShape.projective_bound _
  have := dim_triangle
  omega

theorem dimensions (v : Vertex) : fiberDimension (algebra v) = rank v := by
  cases v with
  | pure => exact dim_pure
  | double => exact dim_double
  | concurrent => exact (along none).1
  | triangle => exact dim_triangle
  | tangent => exact (along none).2.1
  | secant => exact dim_secant
  | cusp => exact (along none).2.2.1
  | regular t => exact (along t).2.2.2

theorem output_dimensions (v : Vertex) : fiberDimension (outputs v) = rank v :=
  (polarPair.fiber_eq _).trans (dimensions v)

theorem law_dimensions (v : Vertex) :
    orbitDimension (algebra v) = 270 + rank v ∧ derivations (algebra v) = 54 - rank v ∧
    orbitDimension (outputs v) = 70 + rank v ∧ derivations (outputs v) = 30 - rank v := by
  have he := Calculator.dimensionData_spec _ (dimensions v)
  have hf := Calculator.dimensionData_spec _ (output_dimensions v)
  have hr : rank v ≤ 8 := by cases v <;> simp [rank]
  simp only [Calculator.dimensionData,Calculator.dimensionsOf,Calculator.Dimensions.mk.injEq,
    show radicalDim relH = 18 by rfl,show embDim relH = 3 by rfl,
    show radicalDim outH = 10 by rfl,show embDim outH = 3 by rfl] at he hf
  omega

theorem rank_lt : rank v < rank u ↔ level v < level u := by
  cases v <;> cases u <;> simp [rank,level]

theorem necessary (h : algebra v ≤ algebra u) (hne : v ≠ u) :
    level v < level u ∧ (v.key = none ∨ v.key = u.key) := by
  have he := jump h hne
  rw [dimensions,dimensions,rank_lt] at he
  exact ⟨he,specialization_key h⟩

end FiniteHilbert.TernaryCubic
