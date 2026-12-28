import FiniteHilbert.NineLower
import FiniteHilbert.NineUpper
import FiniteHilbert.NineComponents
import FiniteHilbert.ClosureDimensions
import FiniteHilbert.ScalarDimensions

/-!
# Orbit and component dimensions for F9 with a tail

The interval bound is used above and below every vertex. It is enough
to know an upper bound at each of the two maximal vertices.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Nine
open Fixed Presentation

theorem steps : UnitSteps (fun i : f9tail.Vertex ↦ f9rank i.idx) :=
  f9tail.steps f9rank (by decide)

variable (s : ℕ)

theorem R_bound : fiberDimension (R₂ s) ≤ 2*(s+3)+4 :=
  ((R_chart (basis s).some).fiber_rank rfl (table_mem _ _)).le.trans (R_upper _)

theorem S_bound : fiberDimension (S₁ s) ≤ 2*(s+3)+3 :=
  ((S_chart (basis s).some).fiber_rank rfl (table_mem _ _)).le.trans (S_upper _)

theorem C_bound : 2*(s+2) ≤ fiberDimension (point s 17) :=
  (C_lower (basis s).some).trans ((C_chart (basis s).some).fiber_rank rfl (table_mem _ _)).ge

theorem dimensions (v : f9tail.Vertex) :
    fiberDimension (diagram s v) = 2*(s+2) + f9rank v.idx := by
  have hf := (fiberDimension_strictMono _).comp (diagram s).strictMono
  have hl := steps.interval_bound hf (f9tail_bottom v)
  change fiberDimension (point s 17) + f9rank v.idx ≤ fiberDimension (diagram s v) + 0 at hl
  have := C_bound s
  rcases union s (diagram s v) with h|h
  · have hu := steps.interval_bound hf ((diagram s).le_iff_le.mp
      (show diagram s v ≤ diagram s (f9tail.enum 0) from h))
    change fiberDimension (diagram s v) + 6 ≤ fiberDimension (R₂ s) + f9rank v.idx at hu
    have := R_bound s
    omega
  have hu := steps.interval_bound hf ((diagram s).le_iff_le.mp
    (show diagram s v ≤ diagram s (f9tail.enum 1) from h))
  change fiberDimension (diagram s v) + 5 ≤ fiberDimension (S₁ s) + f9rank v.idx at hu
  have := S_bound s
  omega

theorem unit :
    UnitSteps (fiberDimension (H := F s)) ∧ UnitSteps (orbitDimension (H := F s)) :=
  dimensions_of_shift (diagram s) steps _ (dimensions s)

theorem principal_dimensions :
    fiberDimension (R₂ s) = 2*(s+3)+4 ∧ fiberDimension (S₁ s) = 2*(s+3)+3 ∧
      fiberDimension (B₂ s) = 2*(s+3)+2 := by
  have h (i : Fin 18) : fiberDimension (point s i) = 2*(s+2)+f9rank i :=
    dimensions s (f9tail.enum i)
  rw [R₂,S₁,B₂,h,h,h]
  change 2*(s+2)+6 = _ ∧ 2*(s+2)+5 = _ ∧ 2*(s+2)+4 = _
  omega

theorem ideal_component_dimensions :
    idealDim (F s) (Space.J '' closure (fiber (R₂ s))) = natDim (2*(s+3)+4) ∧
    idealDim (F s) (Space.J '' closure (fiber (S₁ s))) = natDim (2*(s+3)+3) ∧
    idealDim (F s) (Space.J '' (closure (fiber (R₂ s)) ∩ closure (fiber (S₁ s)))) =
      natDim (2*(s+3)+2) := by
  obtain ⟨hr,hs,hb⟩ := principal_dimensions s
  rw [(component_intersection s).2.2.2.2.1,closure_fiber_dim,closure_fiber_dim,closure_fiber_dim,
    hr,hs,hb]
  exact ⟨rfl,rfl,rfl⟩

theorem law_component_dimensions :
    lawDim (orbitClosure (R₂ s)) = natDim (2*(s+3)+4+offset (F s)) ∧
    lawDim (orbitClosure (S₁ s)) = natDim (2*(s+3)+3+offset (F s)) ∧
    lawDim (orbitClosure (R₂ s) ∩ orbitClosure (S₁ s)) =
      natDim (2*(s+3)+2+offset (F s)) := by
  obtain ⟨hr,hs,hb⟩ := principal_dimensions s
  rw [(component_intersection s).2.1,orbitClosure_dim,orbitClosure_dim,orbitClosure_dim,
    orbit_shift,orbit_shift,orbit_shift,hr,hs,hb]
  exact ⟨rfl,rfl,rfl⟩

end FiniteHilbert.Nine
