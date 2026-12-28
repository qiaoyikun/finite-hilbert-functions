import FiniteHilbert.ScalarCells
import FiniteHilbert.ScalarBound

/-!
# Four levels of the scalar order over a subfield

The zero, constant and positive powers exist over every subfield.
The remaining vertices split into the exact cells.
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


def power (k : Subfield ℂ) (i : ℕ) : vertices k n e :=
  ⟨monoClass (lower n) he.le i,by
    rw [mono_polynomial]
    exact coefficient_form (lower n) (k := k) he.le (by
      intro j; rw [Polynomial.coeff_X_pow]; split
      · exact k.one_mem
      · exact k.zero_mem)⟩

theorem power_eq (k : Subfield ℂ) (hi : Valid n i) (hj : Valid n j) :
    power he k i = power he k j ↔ i = j := by
  rw [Subtype.ext_iff]
  exact mono_inj (lower n) he (by simpa using hi.2) (by simpa using hj.2)

theorem powers :
    Arrow x (constantVertex he k) ↔ ∃ i, Valid n i ∧ x = power he k i := by
  rw [induced_arrow he]
  change x.val ∈ {a | Arrow a (monoClass (lower n) he.le 0)} ↔ _
  rw [constant_sources (lower n) he]
  simp only [Nat.add_sub_cancel,Set.mem_image,Finset.mem_coe,Finset.mem_Icc,
    Valid,Subtype.ext_iff]
  exact exists_congr fun i ↦ and_congr Iff.rfl eq_comm

theorem levels (x : vertices k n e) :
    x = bottom he k ∨ x = constantVertex he k ∨
      (∃ i, Valid n i ∧ x = power he k i) ∨ ∃ J, x ∈ cell he k J := by
  rcases strata (lower n) he x.val with h|h|⟨i,hi,hb,h⟩|⟨r,u,hr,hu,h⟩
  · exact .inl (Subtype.ext h)
  · exact .inr (.inl (Subtype.ext h))
  · exact .inr (.inr (.inl ⟨i,⟨hi,by simpa using hb⟩,Subtype.ext h⟩))
  refine .inr (.inr (.inr ⟨exponents u,?_,h.symm ▸ mem_family he (Common.two_iff.mpr hu) rfl⟩))
  intro j hj
  obtain ⟨h₁,h₂⟩ := exponent_bounds (positive hu) hj
  exact ⟨h₁,h₂.trans (by simpa using hr)⟩

theorem cell_arrow (hx : x ∈ cell he k J) :
    Arrow x y ↔ ∃ i ∈ J, y = power he k i := by
  obtain ⟨hv,u,hu,hj,ha⟩ := hx
  rw [induced_arrow he,ha]
  simp only [Subtype.ext_iff]
  refine (covers (lower n) he (by simpa using degree_le hv) (Common.two_iff.mp hu)).trans ?_
  rw [hj]
  rfl

theorem cell_power (hx : x ∈ cell he k J) (hi : Valid n i) :
    Arrow x (power he k i) ↔ i ∈ J := by
  rw [cell_arrow he hx]
  refine ⟨?_,fun h ↦ ⟨i,h,rfl⟩⟩
  rintro ⟨j,hj,h⟩
  rwa [(power_eq he k hi (hx.1 j hj)).mp h]

theorem cell_eq (hx : x ∈ cell he k I) (hy : x ∈ cell he k J) : I = J := by
  ext i
  exact ⟨fun hi ↦ (cell_power he hy (hx.1 i hi)).mp ((cell_power he hx (hx.1 i hi)).mpr hi),
    fun hi ↦ (cell_power he hx (hy.1 i hi)).mp ((cell_power he hy (hy.1 i hi)).mpr hi)⟩

def height (x : vertices k n e) := fiberDimension x.val - (e-(n+2)+1)

theorem height_bottom (k : Subfield ℂ) : height (bottom he k) = 0 :=
  by simp only [height,Projection.bottom,dim_zero (lower n) he,Nat.sub_self]

theorem height_first (k : Subfield ℂ) : height (constantVertex he k) = 1 :=
  by simp only [height,constantVertex,dim_constant (lower n) he,Nat.add_sub_cancel_left]

theorem height_power (k : Subfield ℂ) (hi : Valid n i) : height (power he k i) = 2 :=
  by simp only [height,power,dim_mono (lower n) he hi.1 (by simpa using hi.2),
      Nat.add_sub_cancel_left]

theorem height_cell (hx : x ∈ cell he k J) : height x = 3 := by
  obtain ⟨hv,u,hu,_,ha⟩ := hx
  rw [height,ha,dim_many (lower n) he (by simpa using degree_le hv) (Common.two_iff.mp hu),
    Nat.add_sub_cancel_left]

theorem source (x : vertices k n e) : (∃ J, x ∈ cell he k J) ↔ height x = 3 := by
  refine ⟨fun ⟨J,h⟩ ↦ height_cell he h,fun h ↦ ?_⟩
  rcases levels he x with rfl|rfl|⟨i,hi,rfl⟩|hx
  · rw [height_bottom] at h; contradiction
  · rw [height_first] at h; contradiction
  · rw [height_power he k hi] at h; contradiction
  exact hx

end FiniteHilbert.LongScalar.Exact
