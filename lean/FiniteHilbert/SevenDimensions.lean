import FiniteHilbert.SevenBounds
import FiniteHilbert.SevenDiagram
import FiniteHilbert.ScalarDimensions

/-! Every cover in either cubic-pencil diagram has drop one. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Presentation Fixed

theorem short_steps : UnitSteps (fun i : f7short.Vertex ↦ shortLevel i.idx) :=
  f7short.steps shortLevel (by decide)

theorem long_steps : UnitSteps (fun i : f7long.Vertex ↦ longLevel i.idx) :=
  f7long.steps longLevel (by decide)

theorem top_bound {s : ℕ} (B : FrameAt s) (hs : s+5 ≠ 6) :
    fiberDimension (ofLaw (H := F s) ⟨table B 0,mem B hs (valid_rep 0)⟩) ≤ s+7 :=
  ((openChart B).fiber_rank (H := F s) rfl (mem B hs (valid_rep 0))).le.trans (upper B hs)

theorem bottom_bound {s : ℕ} (B : FrameAt s) (hs : s+5 ≠ 6) :
    s+2 ≤ fiberDimension (ofLaw (H := F s) ⟨table B 13,mem B hs (valid_rep 13)⟩) :=
  (lower B hs).trans ((closedChart B).fiber_rank (H := F s) rfl (mem B hs (valid_rep 13))).ge

theorem short_dimensions (v : f7short.Vertex) :
    fiberDimension (shortDiagram v) = 2+shortLevel v.idx := by
  have hf := (fiberDimension_strictMono _).comp shortDiagram.strictMono
  exact congrFun (short_steps.squeeze hf f7short_bottom f7short_top (k := 2)
    (bottom_bound (basis 0).some (by decide)) (top_bound (basis 0).some (by decide))) v

theorem long_dimensions (s : ℕ) (he : 7 ≤ s+5) (v : f7long.Vertex) :
    fiberDimension (longDiagram s he v) = s+2+longLevel v.idx := by
  have hf := (fiberDimension_strictMono _).comp (longDiagram s he).strictMono
  exact congrFun (long_steps.squeeze hf f7long_bottom f7long_top (k := s+2)
    (bottom_bound (basis s).some (by omega)) (top_bound (basis s).some (by omega))) v

theorem unit (s : ℕ) (hs : s+5 ≠ 6) :
    UnitSteps (fiberDimension (H := F s)) ∧ UnitSteps (orbitDimension (H := F s)) := by
  rcases (by omega : s = 0 ∨ 7 ≤ s+5) with rfl|he
  · exact dimensions_of_shift shortDiagram short_steps 2 short_dimensions
  exact dimensions_of_shift (longDiagram s he) long_steps (s+2) (long_dimensions s he)

end FiniteHilbert.Seven
