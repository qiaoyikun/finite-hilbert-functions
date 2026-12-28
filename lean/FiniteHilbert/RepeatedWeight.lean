import FiniteHilbert.QuadraticProjection
import FiniteHilbert.ImageHeights
import FiniteHilbert.SharpBudget

/-!
# Bounding a second drop at the same weight

Multiplying by a letter in the kernel outside the image embeds
the surviving kernel of the letters in that of the quadrics.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem repeated (T : Square (embDim H)) (t : ℂ) :
    let A := letters T - (t/2) • 1
    remainder (induced h T) t t + nullity A ≤
      finrank ℂ ((induced h T).eigenspace t) + overlap A := by
  let A := letters T - (t/2) • 1
  by_cases he : LinearMap.ker A ≤ LinearMap.range A
  · have hu : overlap A = nullity A := by
      unfold overlap nullity
      rw [inf_eq_right.mpr he]
    exact Nat.add_le_add (remainder_le _ _ _) hu.ge
  have hex : ∃ x, x ∈ LinearMap.ker A ∧ x ∉ LinearMap.range A := by
    by_contra! hx
    exact he (fun x h ↦ hx x h)
  obtain ⟨x,hx,hx'⟩ := hex
  exact quotient_drop (LinearMap.ker A) (LinearMap.range A) ((induced h T).eigenspace t)
    (LinearMap.range (induced h T - t • 1)) (productLeft hd x)
    (fun _ hy ↦ product_mem_eigen hd hx hy) (detect_product hd hx')

end FiniteHilbert.Terminal.Quadrics
