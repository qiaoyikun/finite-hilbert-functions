import FiniteHilbert.UnmarkedBounds
import FiniteHilbert.UnmarkedOrbit
import FiniteHilbert.ModelCriterion
import FiniteHilbert.RationalForm

/-! Unmarked descent directly from the invariant table. No choice of a
rational root or uniqueness of a marking is assumed. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.Moments
open BinaryForms Parameters Descent
open scoped Classical

variable {d m : ℕ} {hd : 2 ≤ d} {A : Classes (relations d)} {C : Classes (outputs d)}
  {Y : Grid ℂ} {z : ℂ} {k L : Subfield ℂ}

theorem ModelTable.quadratic (h : ModelTable hd A C Y) (hL : moduliField k A ≤ L) :
    ∃ E : IntermediateField L ℂ, FiniteDimensional L E ∧ Module.finrank L E ≤ 2 ∧
      HasForm E A ∧ HasForm E C := by
  obtain ⟨u,_,rfl,rfl,_⟩ := h.first
  exact Ordered.quadratic hL

theorem ModelTable.odd_root (h : ModelTable hd A C Y) (hL : moduliField k A ≤ L)
    (hz : value Y z = 0) (ho : Odd (minpoly L z).natDegree) : HasForm L A ∧ HasForm L C := by
  obtain ⟨u,t,rfl,rfl,rfl,ht⟩ := h.first
  obtain ⟨i,rfl⟩ := (value_packet u t z).mp hz
  exact Ordered.odd_factor hL ht.1 ho

theorem ModelTable.odd_degree (h : ModelTable hd A C Y) (ho : Odd d) : FieldTest A C Y := by
  obtain ⟨u,t,rfl,rfl,_⟩ := h.first
  exact h.criterion fun k ↦ Ordered.odd_degree (k := k) (hd := hd) le_rfl ho

theorem ModelTable.odd_row {K : Type*} [Field K] [DecidableEq K] {φ : K →+* ℂ} {B : Grid K}
    (h : ModelTable hd A C (send φ B)) (hm : 0 < m) (hn : m ≤ d)
    (ho : Odd (((factors d B).getD (m-1) []).length - 1)) : FieldTest A C (send φ B) := by
  obtain ⟨u,t,rfl,rfl,he,ht⟩ := h.first
  rw [(row_entries ht.1 he hm hn).1,Nat.add_sub_cancel,level_degree ht.1] at ho
  exact h.criterion fun k ↦ Ordered.odd_vectors (k := k) (hd := hd) le_rfl ho

theorem FieldTest.integral (h : FieldTest A C Y) :
    let M := (algebraMap ℚ ℂ).fieldRange
    (HasForm ℤ A ↔ entries Y ⊆ (M : Set ℂ)) ∧
    (HasForm ℤ C ↔ entries Y ⊆ (M : Set ℂ)) := by
  simp only [integral_iff_rational,rational_iff_primeField]
  exact h _

end FiniteHilbert.Moments
