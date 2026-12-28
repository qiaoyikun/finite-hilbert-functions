import FiniteHilbert.MinorCompleteSeries
import FiniteHilbert.MinorMinimum
import FiniteHilbert.MinorRootSet

/-! The common orders are finite and supported on the determinant. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

open FiniteHilbert.Segre
open scoped ENat

theorem order_positive (h : Regular (tensor A) first) (hk : k ≤ n) {t : ℂ} {r : ℕ}
    (hr : 0 < r) (hs : (r : ℕ∞) ≤ commonOrder t (system A k)) :
    (op h).HasEigenvalue t ∧ r ≤ k := by
  rw [le_commonOrder (polynomial_space h hk t),system_local h] at hs
  obtain ⟨v,d,hd⟩ := standard_frame ℂ hk
  exact hd.spectrum hr (hs v)

theorem order_bound (h : Regular (tensor A) first) (hk : k ≤ n) (t : ℂ) :
    commonOrder t (system A k) ≤ (k : ℕ∞) := by
  rw [← ENat.forall_natCast_le_iff_le]
  intro r hr
  rw [ENat.coe_le_coe]
  rcases Nat.eq_zero_or_pos r with rfl|hpos
  · exact Nat.zero_le _
  exact (order_positive h hk hpos hr).2

theorem order_off (h : Regular (tensor A) first) (hk : k ≤ n) {t : ℂ}
    (ht : determinant A (point t (-1)) ≠ 0) : commonOrder t (system A k) = 0 := by
  obtain ⟨L,hl⟩ := record (op h)
  have hz := (hl.eqn t 1).symm.trans (profile_off (mt (det_root h hl t).mpr ht) 1)
  rw [pow_one,Submodule.finrank_eq_zero] at hz
  apply le_antisymm _ (zero_le _)
  rw [← ENat.forall_natCast_le_iff_le]
  intro r hr
  rcases Nat.eq_zero_or_pos r with rfl|hpos
  · simp
  have he := (order_positive h hk hpos hr).1
  rw [Module.End.hasEigenvalue_iff,Module.End.eigenspace_def] at he
  exact (he hz).elim

end FiniteHilbert.SymSq.Minors
