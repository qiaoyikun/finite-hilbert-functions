import FiniteHilbert.PencilFixedDimensions
import FiniteHilbert.QuaternaryOrder
import FiniteHilbert.DimensionData

/-! All presentation, law orbit and derivation dimensions of the two quaternary orders. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.OrbitParam
namespace FiniteHilbert.Segre.Four

open Presentation

def dimension : Vertex → ℕ
  | .core i => fixedDim i
  | .moving _ => 15

theorem dimension_bound (v : Vertex) : dimension v ≤ 15 := by
  cases v with
  | core i => exact (by decide : ∀ j, fixedDim j ≤ 15) i
  | moving _ => exact le_rfl

theorem generic_dimension (t : Parameter) : fiberDimension (generic t) = 15 := by
  have hv : Arrow (generic t) (fixed 1) := (covers (.moving t) (.core 1)).mpr rfl
  have he := fiberDimension_strictMono _ hv.lt
  rw [fixed_dimension,show fixedDim 1 = 14 by decide] at he
  have hu : fiberDimension (generic t) < 16 := presentation_lt (by decide) _
  omega

theorem dimensions (v : Vertex) : fiberDimension (diagram v) = dimension v := by
  cases v with
  | core i => exact fixed_dimension i
  | moving t => exact generic_dimension t

theorem dual_dimensions (v : Vertex) : fiberDimension (dualDiagram v) = dimension v :=
  (dual_pair v).presentation.trans (dimensions v)

theorem law_dimensions (v : Vertex) :
    orbitDimension (diagram v) = 12 + dimension v ∧ derivations (diagram v) = 24 - dimension v ∧
    orbitDimension (dualDiagram v) = 96 + dimension v ∧
    derivations (dualDiagram v) = 48 - dimension v := by
  have he := Calculator.dimensionData_spec _ (dimensions v)
  have hf := Calculator.dimensionData_spec _ (dual_dimensions v)
  have hr := dimension_bound v
  simp only [Calculator.dimensionData,Calculator.dimensionsOf,Calculator.Dimensions.mk.injEq,
    show radicalDim [1,4,2] = 6 by rfl,show embDim [1,4,2] = 4 by rfl,
    show radicalDim [1,4,8] = 12 by rfl,show embDim [1,4,8] = 4 by rfl] at he hf
  omega

end FiniteHilbert.Segre.Four
