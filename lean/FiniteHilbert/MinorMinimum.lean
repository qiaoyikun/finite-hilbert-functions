import FiniteHilbert.CommonMinorOrder
import FiniteHilbert.UpperMinorIndex

/-! Exact local nullity as a minimum over the upper half of the minor orders. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open scoped ENat

def upperMinimum (A : Projection n 2) (t : ℂ) (j : ℕ) : ℕ∞ :=
  ⨅ k : ℕ, ⨅ (_ : k ≤ n), ⨅ (_ : n ≤ 2*k),
    ((j * (n-k) : ℕ) : ℕ∞) + commonOrder t (system A k)

theorem polynomial_space (h : Regular (tensor A) first) (hk : k ≤ n) (t : ℂ) :
    system A k ≤ localSpace t 0 0 := by
  simpa using (localBound_iff h t 0 0).mpr (Nat.zero_le _) k hk

theorem minimum_formula (h : Regular (tensor A) first) (t : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    (finrank ℂ (LinearMap.ker (shift (op h) t ^ j)) : ℕ∞) = upperMinimum A t j := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro r
  rw [ENat.coe_le_coe,← upper_iff h t hj]
  simp only [upperMinimum,le_iInf_iff,UpperBound]
  exact forall_congr' fun k ↦ forall_congr' fun hk ↦ forall_congr' fun _ ↦
    weighted_order (polynomial_space h hk t) _ _

end FiniteHilbert.SymSq.Minors
