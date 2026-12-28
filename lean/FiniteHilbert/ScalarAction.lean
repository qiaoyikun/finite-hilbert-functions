import FiniteHilbert.ScalarLevels

/-!
# Every order isomorphism permutes the positive powers and transports the exact cells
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


theorem power_image (hi : Valid n i) :
    ∃ j, Valid n j ∧ q (power he k i) = power hf K j := by
  rw [← powers hf,← first_map he hf q]
  exact (apply_covBy_apply_iff q).mpr ((powers he).mpr ⟨i,hi,rfl⟩)

def index (i : ℕ) := if hi : Valid n i then (power_image he hf q hi).choose else i

theorem index_valid (hi : Valid n i) : Valid n (index he hf q i) := by
  rw [index,dif_pos hi]
  exact (power_image he hf q hi).choose_spec.1

theorem map_index (hi : Valid n i) : q (power he k i) = power hf K (index he hf q i) := by
  rw [index,dif_pos hi]
  exact (power_image he hf q hi).choose_spec.2

theorem index_symm (i : ℕ) : index hf he q.symm (index he hf q i) = i := by
  by_cases hi : Valid n i
  · have hx := map_index hf he q.symm (index_valid he hf q hi)
    rw [← map_index he hf q hi,OrderIso.symm_apply_apply] at hx
    exact (power_eq he k (index_valid hf he q.symm (index_valid he hf q hi)) hi).mp hx.symm
  simp [index,hi]

def action : Equiv.Perm ℕ where
  toFun := index he hf q
  invFun := index hf he q.symm
  left_inv := index_symm he hf q
  right_inv := index_symm hf he q.symm

theorem map_power (hi : Valid n i) : q (power he k i) = power hf K (action he hf q i) :=
  map_index he hf q hi

theorem image_source (hx : x ∈ cell he k J) : ∃ I, q x ∈ cell hf K I := by
  have hu := height_cell he hx
  rcases levels hf (q x) with h|h|⟨i,hi,h⟩|h
  · rw [← Projection.bottom_map he hf q,q.injective.eq_iff] at h
    rw [h,height_bottom] at hu
    contradiction
  · rw [← first_map he hf q,q.injective.eq_iff] at h
    rw [h,height_first] at hu
    contradiction
  · have ha := congrArg q.symm h
    rw [OrderIso.symm_apply_apply,map_index hf he q.symm hi] at ha
    rw [ha,height_power he k (index_valid hf he q.symm hi)] at hu
    contradiction
  exact h

theorem image_forward (hx : x ∈ cell he k J) : q x ∈ cell hf K (J.image (action he hf q)) := by
  obtain ⟨I,hI⟩ := image_source he hf q hx
  suffices J.image (action he hf q) = I by rwa [this]
  ext i
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    change index he hf q j ∈ I
    rw [← cell_power hf hI (index_valid he hf q (hx.1 _ hj)),← map_index he hf q (hx.1 _ hj)]
    exact (apply_covBy_apply_iff q).mpr ((cell_power he hx (hx.1 _ hj)).mpr hj)
  intro hi
  have hv := hI.1 i hi
  have hh := (apply_covBy_apply_iff q.symm).mpr ((cell_power hf hI hv).mpr hi)
  rw [OrderIso.symm_apply_apply,map_power hf he q.symm hv] at hh
  exact ⟨_,(cell_power he hx (index_valid hf he q.symm hv)).mp hh,index_symm hf he q.symm i⟩

theorem image_iff :
    q x ∈ cell hf K (J.image (action he hf q)) ↔ x ∈ cell he k J := by
  refine ⟨fun hx ↦ ?_,image_forward he hf q⟩
  have hy := image_forward hf he q.symm hx
  change q.symm (q x) ∈ cell he k ((J.image (action he hf q)).image (action he hf q).symm) at hy
  simpa [Finset.image_image,Function.comp_def] using hy

end FiniteHilbert.LongScalar.Exact
