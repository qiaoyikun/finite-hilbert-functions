import FiniteHilbert.ScalarTerminalBound
import FiniteHilbert.ScalarDimensions
import FiniteHilbert.QuarticFlags
import FiniteHilbert.DimensionData

/-!
# Exact orbit and derivation dimensions at a terminal quartic
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.TerminalQuartic

open Presentation Vertex

theorem bounds (v : Vertex) :
    1 ≤ fiberDimension (diagram v) ∧ fiberDimension (diagram v) ≤ 3 := by
  have h := diagram_has v
  obtain ⟨t,ht⟩ := nonzero_chart (h.ne_zero (diagram v).out.property)
  rw [(chart_iff _ ht).mp (h.shear t)]
  exact ScalarTail.terminal_bounds (H := H) frame _ (by decide) rfl (mem _)

theorem along {t : Option ℂ} {m : Vertex} (h : Middle t m) :
    fiberDimension (diagram Vertex.pure) = 1 ∧ fiberDimension (diagram m) = 2 ∧
    fiberDimension (diagram (regular t)) = 3 := by
  have h₀ := (bounds Vertex.pure).1
  have h₃ := (bounds (regular t)).2
  have h₁ : fiberDimension (diagram Vertex.pure) < fiberDimension (diagram m) :=
    fiberDimension_strictMono H ((full_chain h).2.2 0).lt
  have h₂ : fiberDimension (diagram m) < fiberDimension (diagram (regular t)) :=
    fiberDimension_strictMono H ((full_chain h).2.2 1).lt
  omega

theorem dimensions (v : Vertex) : fiberDimension (diagram v) = 1 + level v := by
  cases v with
  | pure => exact (along (t := none) (.inl rfl)).1
  | triple => exact (along (t := none) (.inl rfl)).2.1
  | double => exact (along (t := some special) (.inr ⟨rfl,rfl⟩)).2.1
  | regular t => exact (along (t := t) (.inl rfl)).2.2

theorem law_dimensions (v : Vertex) :
    orbitDimension (diagram v) = 81 + level v ∧ derivations (diagram v) = 19 - level v := by
  have he := Calculator.dimensionData_spec _ (dimensions v)
  have h : radicalDim H = 10 := rfl
  have h' : embDim H = 2 := rfl
  simp only [Calculator.dimensionData,Calculator.dimensionsOf,Calculator.Dimensions.mk.injEq,
    h,h'] at he
  have hb := (bounds v).2
  rw [dimensions] at hb
  omega

theorem unit_steps :
    UnitSteps (fiberDimension (H := H)) ∧ UnitSteps (orbitDimension (H := H)) :=
  dimensions_of_shift diagram
    (fun _ _ h ↦ ((edge_iff _ _).mp ((cover_iff _ _).mp h)).2) 1 dimensions

end FiniteHilbert.TerminalQuartic
