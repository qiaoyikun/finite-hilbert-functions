import FiniteHilbert.CyclicDeterminantLimit
import FiniteHilbert.FixedOutputChange

/-! The determinant criterion in any output chart, keeping the change simultaneous. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision SymSq.Minors
variable {n k r m : ℕ} {A B : Projection n 2} {L M : Blocks ℂ}

def CyclicSystem (A : Projection n 2) :=
  ∃ (w : Vec 2 ≃ₗ[ℂ] Vec 2) (L : Blocks ℂ),
    SymSq.Fixed.Has (pull A LinearMap.id w.toLinearMap) L ∧ Thin L

theorem CyclicSystem.top (ha : CyclicSystem A) :
    SymSq.Fixed.Limit A B ↔ system B n ≤ system A n := by
  refine ⟨fun h ↦ h.inclusion n,fun h ↦ ?_⟩
  obtain ⟨w,L,hw,hL⟩ := ha
  rw [← SymSq.Fixed.change_iff w,top_iff hw hL,← change_system,← change_system]
  exact Submodule.map_mono h

theorem CyclicSystem.determinant (ha : CyclicSystem A) :
    SymSq.Fixed.Limit A B ↔ ∃ c : ℂ, c • determinant A = determinant B := by
  rw [ha.top,det_span,det_span,Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton]

end FiniteHilbert.Segre.Compression
