import FiniteHilbert.MinorDetLine
import FiniteHilbert.GramEvaluation

/-! For any pencil the determinant detects membership in the singular locus. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

open SingularPencil
variable {n : ℕ} {A : Projection n 2} {a : Classes [1,n,2]}

theorem determinant_eq (A : Projection n 2) (z) :
    determinant A z = (LinearMap.toMatrix' (readMember n z (law A))).det := by
  unfold determinant Minors.minor
  congr 1
  ext i j
  exact (Segre.Four.read_entry A z i j).symm

theorem determinant_zero (ha : law A ∈ orbit a) :
    determinant A = 0 ↔ a ∈ locus n := by
  rw [in_locus ha,singular_iff]
  constructor
  · intro h z
    apply (read_det z).mp
    rw [← determinant_eq,h]
    rfl
  intro h
  funext z
  rw [determinant_eq]
  exact (read_det z).mpr (h z)

theorem regular_system (ha : law A ∈ orbit a) :
    system A n ≠ ⊥ ↔ a ∉ locus n := by
  rw [det_span,Ne,Submodule.span_singleton_eq_bot,determinant_zero ha]

end FiniteHilbert.SymSq.Minors
