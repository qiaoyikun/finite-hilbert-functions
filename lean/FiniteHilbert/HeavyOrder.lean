import FiniteHilbert.HeavyMarks

/-! For large enough homogenizing degree, the punctured affine
diagram is exactly a lower set of the terminal binary diagram. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Marked
open scoped Classical
open LongScalar Parameters Descent

variable {d n e r : ℕ} {v u : Vec d} {i j : Fin d}
variable {H : HF} (D : Diagram H d) (he : n+2 < e) (hn : n < d)
variable {k L : Subfield ℂ}
open Presentation

variable (hb : 2*n ≤ d)

include hb in
theorem heavy_le (x y : Punctured he) :
    forget D he hn x ≤ forget D he hn y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_,fun h ↦ monotone D he hn h⟩
  obtain ⟨z,hz,heq⟩ := (lift_le D he hn _ _).mp h
  exact ((injective_iff D he hn).mpr hb heq).symm.trans_le hz

def heavyIso (hb : 2*n ≤ d) : Punctured he ≃o Set.range (forget D he hn) where
  toEquiv := Equiv.ofInjective _ ((injective_iff D he hn).mpr hb)
  map_rel_iff' := heavy_le D he hn hb _ _

include hb in
theorem heavy_arrow (x y : Punctured he) :
    Arrow (forget D he hn x) (forget D he hn y) ↔ Arrow x.val y.val := by
  rw [Arrow,Arrow,← punctured_cover he]
  refine ⟨fun h ↦ ?_,map_cover D he hn⟩
  obtain ⟨z,hz,heq⟩ := (lift_cover D he hn _ _).mp h
  exact (injective_iff D he hn).mpr hb heq ▸ hz

theorem forget_drop (x y : Punctured he) :
    fiberDimension (forget D he hn x) - fiberDimension (forget D he hn y) =
      fiberDimension x.val - fiberDimension y.val := by
  rw [dimension D he hn x,dimension D he hn y]
  omega

theorem range_independent {e' : ℕ} (he' : n+2 < e') :
    Set.range (forget D he hn) = Set.range (forget D he' hn) := by
  ext a
  obtain ⟨v,rfl⟩ := D.onto a
  rw [image_iff,image_iff]

end FiniteHilbert.BinaryForms.Marked
