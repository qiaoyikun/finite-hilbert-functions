import FiniteHilbert.CyclicSingularLimit
import FiniteHilbert.DeterminantChart
import FiniteHilbert.FixedClosureCriterion

/-! The last minor space alone cuts out the ordered closure of a cyclic pencil. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision SymSq.Minors
variable {n k r m : ℕ} {A B : Projection n 2} {L M : Blocks ℂ}

theorem top_iff (ha : SymSq.Fixed.Has A L) (hL : Thin L) :
    SymSq.Fixed.Limit A B ↔ system B n ≤ system A n := by
  refine ⟨fun h ↦ h.inclusion n,fun h ↦ ?_⟩
  rcases determinant_chart ha h with hs | ⟨M,hb,he⟩
  · exact singular_limit ha hL hs
  exact SymSq.Fixed.of_dominance ha hb
    ((hL.dominates ha.valid (ha.size_eq.trans hb.size_eq.symm)).mpr he)

theorem determinant_iff (ha : SymSq.Fixed.Has A L) (hL : Thin L) :
    SymSq.Fixed.Limit A B ↔ ∃ c : ℂ, c • determinant A = determinant B := by
  rw [top_iff ha hL,det_span,det_span,Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton]

end FiniteHilbert.Segre.Compression
