import FiniteHilbert.ScalarElementary
import FiniteHilbert.LongScalarValencies

/-! The order detects the degree bound, including the case n = 0.
Count the upper covers of the unique upper cover of the least
element. All of these vertices are defined over the base. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.LongScalar
open scoped Classical
open BinaryForms BinaryForms.Marked Parameters Descent
variable {n e f : ℕ} (he : n+2 < e) {k L : Subfield ℂ}
variable {a b : Space n e}

namespace Projection

variable {m : ℕ} (hf : m+2 < f)

def bottom (k : Subfield ℂ) : vertices k n e :=
  ⟨_,origin_model he k⟩

def constantVertex (k : Subfield ℂ) : vertices k n e :=
  ⟨monoClass (lower n) he.le 0,by
    rw [mono_polynomial]
    exact coefficient_form (lower n) (k := k) he.le (by
      intro i; rw [Polynomial.coeff_X_pow]; split
      · exact k.one_mem
      · exact k.zero_mem)⟩

theorem first (k : Subfield ℂ) (x : vertices k n e) :
    Arrow x (bottom he k) ↔ x = constantVertex he k := by
  rw [induced_arrow he k,Subtype.ext_iff]
  exact only_constant _ he

theorem degree (k : Subfield ℂ) :
    {x : vertices k n e | Arrow x (constantVertex he k)}.encard = ↑n := by
  have h := congrArg Prod.fst ((valencies_over he k (constantVertex he k)).trans
    (valencies_constant (lower n) he))
  simpa only [Nat.add_sub_cancel] using h

theorem bottom_map (j : vertices k n e ≃o vertices L m f) :
    j (bottom he k) = bottom hf L := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a,ha⟩ := j.surjective (bottom hf L)
    rw [← ha,j.le_iff_le]
    exact least _ he _
  exact least _ hf _

theorem first_map (j : vertices k n e ≃o vertices L m f) :
    j (constantVertex he k) = constantVertex hf L := by
  rw [← first hf L,← bottom_map he hf j]
  exact (apply_covBy_apply_iff j).mpr ((first he k _).mpr rfl)

include he hf in
theorem bound_eq (j : vertices k n e ≃o vertices L m f) : n = m := by
  have h : {x : vertices k n e | Arrow x (constantVertex he k)}.encard =
      {y : vertices L m f | Arrow y (constantVertex hf L)}.encard := by
    rw [← first_map he hf j]
    exact Set.encard_congr (j.toEquiv.subtypeEquiv fun x ↦ (apply_covBy_apply_iff j).symm)
  rw [degree he k,degree hf L] at h
  exact Nat.cast_injective h

end Projection

end FiniteHilbert.LongScalar
