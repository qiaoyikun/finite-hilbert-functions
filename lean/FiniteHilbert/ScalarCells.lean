import FiniteHilbert.ScalarExactSources
import FiniteHilbert.ScalarPartitions

/-!
# Exact lower-cover sets among classes with a model over k
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}
variable (he : n+2 < e) (hf : n+2 < f) {x y : vertices k n e}

def cell (k : Subfield ℂ) (J : Finset ℕ) : Set (vertices k n e) :=
  {x | Common.Labels n J ∧ x.val ∈ family he J}

theorem cell_valid (hx : x ∈ cell he k J) : Common.Labels n J := hx.1

theorem cell_large (k : Subfield ℂ) (hv : Common.Labels n js.toFinset) (hl : 3 ≤ best js) :
    Nonempty (↥(cell he k js.toFinset) ≃ k) := by
  obtain ⟨g⟩ := large he k hv hl
  let q : ↥(cell he k js.toFinset) ≃ ↥(family he js.toFinset ∩ vertices k n e) := {
    toFun x := ⟨x.val.val,x.property.2,x.val.property⟩
    invFun y := ⟨⟨y.val,y.property.2⟩,hv,y.property.1⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact ⟨q.trans g⟩

theorem cell_count (k : Subfield ℂ) (hv : Common.Labels n js.toFinset) :
    (cell he k js.toFinset).encard =
      if 2 ≤ best js then if best js = 2 then 1 else ⊤ else 0 := by
  split
  next hb =>
    split
    next he' =>
      obtain ⟨a,ha,hf'⟩ := small he hv he'
      rw [Set.encard_eq_one]
      refine ⟨⟨a,ha.extend k⟩,?_⟩
      ext x
      change (Common.Labels n js.toFinset ∧ x.val ∈ family he _) ↔ _
      rw [hf',and_iff_right hv,Set.mem_singleton_iff,Set.mem_singleton_iff,Subtype.ext_iff]
    next h =>
      obtain ⟨q⟩ := cell_large he k hv (by omega)
      exact Set.encard_eq_top (Set.infinite_coe_iff.mp (q.infinite_iff.mpr inferInstance))
  next hb =>
    apply Set.encard_eq_zero.mpr
    exact Set.eq_empty_of_forall_notMem fun _ h ↦ hb ((nonempty he).mp ⟨_,h.2⟩)

theorem cell_single (k : Subfield ℂ) (hv : Common.Labels n js.toFinset) :
    (cell he k js.toFinset).encard = 1 ↔ best js = 2 := by
  rw [cell_count he k hv]
  split_ifs <;> simp_all
  omega

theorem cell_possible (k : Subfield ℂ) (hv : Common.Labels n js.toFinset) :
    (cell he k js.toFinset).encard ≠ 0 ↔ 2 ≤ best js := by
  rw [cell_count he k hv]
  split_ifs <;> simp_all

def Valid (n i : ℕ) := 0 < i ∧ i ≤ n

theorem pair_labels (hi : Valid n i) (hj : Valid n j) :
    Common.Labels n [j,i].toFinset := by
  intro a ha
  simp at ha
  rcases ha with rfl|rfl
  · exact hj
  exact hi

theorem pair_nonzero (k : Subfield ℂ) (hi : Valid n i) (hj : Valid n j) (hij : i < j) :
    (cell he k {i,j}).encard ≠ 0 ↔ i ∣ j := by
  simpa only [List.toFinset_cons,List.toFinset_nil,
    Finset.insert_comm j i] using
    (cell_possible he k (pair_labels hi hj)).trans (pair_possible hi.1 hij)

theorem pair_one (k : Subfield ℂ) (hi : Valid n i) (hj : Valid n j) (hij : i < j) :
    (cell he k {i,j}).encard = 1 ↔ j = i+i := by
  simpa only [List.toFinset_cons,List.toFinset_nil,
    Finset.insert_comm j i] using
    (cell_single he k (pair_labels hi hj)).trans (pair_unique hi.1 hij)

theorem triple_one (k : Subfield ℂ) (hi : Valid n i) (hj : Valid n j) (hr : Valid n r)
    (hij : i < j) (hjr : j < r) :
    (cell he k {i,j,r}).encard = 1 ↔ r = i+j := by
  have hv : Common.Labels n [r,i,j].toFinset := by
    intro a ha
    simp at ha
    rcases ha with rfl|rfl|rfl
    · exact hr
    · exact hi
    exact hj
  simpa only [List.toFinset_cons,List.toFinset_nil,
    Finset.insert_comm r i,Finset.insert_comm r j] using
    (cell_single he k hv).trans (triple_unique hi.1 hij hjr)

end FiniteHilbert.LongScalar.Exact
