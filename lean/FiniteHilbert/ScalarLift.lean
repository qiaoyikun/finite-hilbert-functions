import FiniteHilbert.ScalarReindex

/-!
# The relabelling equivalence preserves and reflects specialization
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms hiding bottom
open BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}
variable (he : n+2 < e) (hf : n+2 < f) {x y : vertices k n e}
variable {p : Equiv.Perm ℕ}
open Presentation
variable {I : Finset ℕ}

variable (hp : Allowed n p) (m : Matching he hf k K p)


theorem lower_constant :
    Arrow (constantVertex he k) y ↔ y = bottom he k := by
  rw [induced_arrow he k,Subtype.ext_iff]
  exact covers_constant (lower n) he

theorem lower_power (hi : Valid n i) :
    Arrow (power he k i) y ↔ y = constantVertex he k := by
  rw [induced_arrow he k,Subtype.ext_iff]
  exact covers_mono (lower n) he (by simpa using hi.2) hi.1

theorem no_target : ¬Arrow (bottom he k) y := by
  rw [induced_arrow he k]
  exact no_cover_to_origin _ he

theorem remap_arrow :
    Arrow (remap he hf hp m x) (remap he hf hp m y) ↔ Arrow x y := by
  rcases levels he x with rfl|rfl|⟨i,hi,rfl⟩|⟨J,hx⟩
  · rw [remap_zero]
    exact iff_of_false (no_target hf) (no_target he)
  · rw [remap_constant,lower_constant,lower_constant,← remap_zero he hf hp m,
      (remap he hf hp m).injective.eq_iff]
  · rw [remap_power he hf hp m hi,lower_power hf ((hp.valid _).mp hi),
      lower_power he hi,← remap_constant he hf hp m,(remap he hf hp m).injective.eq_iff]
  have h : remap he hf hp m x ∈ cell hf K (J.image p) := by
    rw [remap_cell he hf hp m (⟨x,hx⟩ : ↥(cell he k J))]
    exact (m J _).property
  rw [cell_arrow hf h,cell_arrow he hx]
  constructor
  · rintro ⟨j,hj,hy⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i,hi,(remap he hf hp m).injective (hy.trans (remap_power he hf hp m (hx.1 _ hi)).symm)⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨p i,Finset.mem_image_of_mem _ hi,remap_power he hf hp m (hx.1 _ hi)⟩

theorem order :
    y ≤ x ↔ ((x = y ∨ y = bottom he k) ∨ (x ≠ bottom he k ∧ y = constantVertex he k)) ∨
      Arrow x y := by
  have h : ∃ t, Describes (lower n) he t x.val := by
    rcases normal (lower n) he x.val with hx|⟨r,hr,u,hx⟩
    · rw [hx]; exact ⟨_,.zero⟩
    rw [hx]
    by_cases hu : Constant u
    · rw [algebra_constant (lower n) he hr hu]; exact ⟨_,.power hr⟩
    exact ⟨_,.many hr hu⟩
  obtain ⟨_,hx⟩ := h
  rw [induced_arrow he]
  simp only [ne_eq,Subtype.ext_iff]
  exact hx.order

def lift (hp : Allowed n p) (m : Matching he hf k K p) :
    vertices k n e ≃o vertices K n f where
  toEquiv := remap he hf hp m
  map_rel_iff' := by
    intro y x
    rw [order hf,order he,remap_arrow,← remap_zero he hf hp m,← remap_constant he hf hp m]
    simp only [ne_eq,(remap he hf hp m).injective.eq_iff]

end FiniteHilbert.LongScalar.Exact
