import FiniteHilbert.GramWidths
import FiniteHilbert.QuaternaryMatrices

/-! The quadratic and cubic minor widths on all fixed classes. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

def fixedRanks : Fin 21 → ℕ × ℕ :=
  ![(3,4),(3,4),(3,4),(3,3),(3,4),(3,3),(3,3),
    (3,3),(3,2),(2,2),(3,2),(2,2),(3,3),(3,1),
    (3,1),(2,1),(3,1),(2,1),(3,0),(1,0),(1,0)]

def results (M : MatrixPair) :=
  (measure (quadratic M.A M.B),measure (cubic M.A M.B))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem compute (i : Fin 21) : results (fixedMatrices i) = fixedRanks i := by
  fin_cases i <;> decide

theorem results_eq (M : MatrixPair) :
    results M = (width M.realize 2,width M.realize 3) := by
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [results,width_two M.A M.B _ hi,width_three M.A M.B _ hi]
  rfl

theorem fixed_width {A : Projection 4 2} {i : Fin 21}
    (ha : law A ∈ orbit (fixed i)) : (width A 2,width A 3) = fixedRanks i := by
  have he := (class_tensor ha (fixed_integral i)).mp rfl
  rw [width_eq he,width_eq he,← results_eq,compute]

end FiniteHilbert.Segre.Four.Probe
