import FiniteHilbert.ScalarAction
import FiniteHilbert.ScalarRigidity

/-!
# Allowed permutations of the positive powers and the induced cell bijections
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}
variable (he : n+2 < e) (hf : n+2 < f) {x y : vertices k n e}
variable {p : Equiv.Perm ℕ}
open Presentation
variable {I : Finset ℕ}
variable (q : vertices k n e ≃o vertices K n f)


abbrev Matching (k K : Subfield ℂ) (p : Equiv.Perm ℕ) :=
  ∀ J, ↥(cell he k J) ≃ ↥(cell hf K (J.image p))

def onCells : Matching he hf k K (action he hf q) :=
  fun _ ↦ q.toEquiv.subtypeEquiv fun _ ↦ (image_iff he hf q).symm

theorem counts : Preserves he hf k K (action he hf q) where
  outside _ hi := dif_neg hi
  counts J := Set.encard_congr (onCells he hf q J)

theorem restrict : Allowed n (action he hf q) := (counts he hf q).allowed

theorem labels (hn : n ≠ 2) (hi : Valid n i) : q (power he k i) = power hf K i := by
  rw [map_power he hf q hi,(restrict he hf q).resolve_right (fun hh ↦ hn hh.1)]
  rfl

include he hf in
theorem shifts (x : vertices k n e) :
    fiberDimension x.val + f = fiberDimension (q x).val + e := by
  rcases levels he x with rfl|rfl|⟨i,hi,rfl⟩|⟨J,hx⟩
  · rw [Projection.bottom_map he hf q]
    change fiberDimension (origin _ _) + f = fiberDimension (origin _ _) + e
    rw [dim_zero (lower n) he,dim_zero (lower n) hf]
    omega
  · rw [first_map he hf q]
    change fiberDimension (monoClass _ _ 0) + f = fiberDimension (monoClass _ _ 0) + e
    rw [dim_constant (lower n) he,dim_constant (lower n) hf]
    omega
  · rw [map_index he hf q hi]
    have h := height_power he k hi
    have g := height_power hf K (index_valid he hf q hi)
    unfold height at h g
    omega
  have h := height_cell he hx
  have g := height_cell hf (image_forward he hf q hx)
  unfold height at h g
  omega

end FiniteHilbert.LongScalar.Exact
