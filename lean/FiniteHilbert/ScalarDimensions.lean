import FiniteHilbert.ScalarBounds
import FiniteHilbert.CubicDiagram
import FiniteHilbert.QuarticDiagram
import FiniteHilbert.FixedRanks
import FiniteHilbert.BinaryDimensions

/-! Dimensions for F5 and F6. -/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace FiniteHilbert
open Presentation

theorem dimensions_of_shift {H : HF} {P : Type} [PartialOrder P] (e : P ≃o Classes H)
    {r : P → ℕ} (hr : UnitSteps r) (k : ℕ) (hd : ∀ i, fiberDimension (e i) = k + r i) :
    UnitSteps (fiberDimension (H := H)) ∧ UnitSteps (orbitDimension (H := H)) := by
  apply unit_dimensions e
  intro x y h
  rw [Function.comp_apply,Function.comp_apply,hd,hd,Nat.add_assoc,hr h]

namespace ScalarTail
variable {s : ℕ}

theorem bounds {d e : ℕ} {H : HF} (B : Frame e d (radicalDim H)) (c : Coeff)
    (hd : 2 ≤ d) (he : d ≤ e) (hn : embDim H = 2) (hm : law B c ∈ X H) :
    e-d+1 ≤ fiberDimension (ofLaw (H := H) ⟨law B c,hm⟩) ∧
    fiberDimension (ofLaw (H := H) ⟨law B c,hm⟩) ≤ e := by
  rw [(chart B c hd he).fiber_rank hn hm,test_rank]
  exact ⟨rank_lower B c hd he,rank_upper B c hd he⟩

namespace Three

theorem limits (s : ℕ) (i : Fin 3) :
    s+1 ≤ fiberDimension (diagram s i) ∧ fiberDimension (diagram s i) ≤ s+3 := by
  let B := (family3 s).frame.some
  simpa only [Nat.add_sub_cancel] using
    bounds (H := Cubic.F s) B (rep s i) (by decide) (by omega) rfl ((family3 s).mem B _)

theorem steps : UnitSteps (Fin.val : Fin 3 → ℕ) := fun _ _ h ↦ (chain_cov _ _).mp h

theorem dimensions (s : ℕ) (i : Fin 3) :
    fiberDimension (diagram s i) = s+1+i.val := by
  have hf := (fiberDimension_strictMono _).comp (diagram s).strictMono
  exact congrFun (steps.squeeze hf (a := 0) (b := Fin.last 2) Fin.zero_le Fin.le_last
    (k := s+1) (limits s 0).1 (limits s _).2) i

theorem unit (s : ℕ) : UnitSteps (fiberDimension (H := Cubic.F s)) ∧
    UnitSteps (orbitDimension (H := Cubic.F s)) :=
  dimensions_of_shift (diagram s) steps (s+1) (dimensions s)

end Three

namespace Four
open Fixed

theorem limits (s : ℕ) (i : f6.Vertex) :
    s+2 ≤ fiberDimension (diagram s i) ∧ fiberDimension (diagram s i) ≤ s+5 := by
  let B := (family4 s).frame.some
  simpa only [show s+5-4+1 = s+2 by omega] using
    bounds (H := Quartic.F s) B (rep i.idx) (by decide) (by omega) rfl ((family4 s).mem B _)

theorem steps : UnitSteps (fun i : f6.Vertex ↦ level i.idx) := f6.steps level (by decide)

theorem dimensions (s : ℕ) (i : f6.Vertex) :
    fiberDimension (diagram s i) = s+2+level i.idx := by
  have hf := (fiberDimension_strictMono _).comp (diagram s).strictMono
  exact congrFun (steps.squeeze hf f6_bottom f6_top
    (k := s+2) (limits s _).1 (limits s _).2) i

theorem unit (s : ℕ) : UnitSteps (fiberDimension (H := Quartic.F s)) ∧
    UnitSteps (orbitDimension (H := Quartic.F s)) :=
  dimensions_of_shift (diagram s) steps (s+2) (dimensions s)

end Four
end ScalarTail
end FiniteHilbert
