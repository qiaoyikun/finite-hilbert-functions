import FiniteHilbert.AlgebraicBase
import FiniteHilbert.MinimumTable

/-!
# The least algebraically closed field of definition

This concerns the unmarked unital algebra. We make no descent
assumption about the intersection of arbitrary fields of definition.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {k L : Subfield ℂ} {H : HF} {a : Classes H} {x : Table H}

def classField (k : Subfield ℂ) (a : Classes H) : Subfield ℂ :=
  sInf {L : Subfield ℂ | k ≤ L ∧ IsAlgClosed L ∧ Descent.HasForm L a}

theorem MinimumTable.le_of_form (hx : MinimumTable k a x)
    [IsAlgClosed L] (hk : k ≤ L) (hf : Descent.HasForm L a) :
    fieldOf k (Set.range x) ≤ L := by
  obtain ⟨B,_,hl,hs⟩ := form_parameters hf k
  obtain ⟨_,ht,y,hy,ha,_⟩ := representative k (a := a) (j := orbitDimension a) rfl
  have he := coordinates_algebraic hs ht.stable (ht.finite _) ⟨ha,hy⟩
  exact (hx.field_le ha).trans ((fieldOf_le he).trans (fieldOf_le_closed hk hl))

theorem MinimumTable.classField_eq (hx : MinimumTable k a x) :
    classField k a = fieldOf k (Set.range x) := by
  apply le_antisymm
  · exact sInf_le ⟨base_le _ _,inferInstance,form_of_table hx.mem (subset_fieldOf k _)⟩
  refine le_sInf fun L h ↦ ?_
  letI := h.2.1
  exact hx.le_of_form h.1 h.2.2

theorem classField_isLeast (k : Subfield ℂ) (a : Classes H) :
    IsLeast {L : Subfield ℂ | k ≤ L ∧ IsAlgClosed L ∧ Descent.HasForm L a} (classField k a) := by
  obtain ⟨x,hx⟩ := minimum_table k a
  refine ⟨?_,fun _ h ↦ sInf_le h⟩
  rw [hx.classField_eq]
  exact ⟨base_le _ _,inferInstance,form_of_table hx.mem (subset_fieldOf k _)⟩

instance classField_isAlgClosed (k : Subfield ℂ) (a : Classes H) :
    IsAlgClosed (classField k a) := (classField_isLeast k a).1.2.1

instance classField_countable (k : Subfield ℂ) [Countable k] (a : Classes H) :
    Countable (classField k a) := by
  obtain ⟨x,hx⟩ := minimum_table k a
  rw [hx.classField_eq]
  exact (field_countable k (Set.countable_range _)).to_subtype

theorem classField_le_iff [IsAlgClosed L] (hk : k ≤ L) :
    classField k a ≤ L ↔ Descent.HasForm L a := by
  refine ⟨fun h ↦ ?_,fun hf ↦ (classField_isLeast k a).2 ⟨hk,inferInstance,hf⟩⟩
  obtain ⟨x,hx⟩ := minimum_table k a
  rw [hx.classField_eq] at h
  exact form_of_table hx.mem fun _ hz ↦ h (subset_fieldOf _ _ hz)


theorem base_le_classField (k : Subfield ℂ) (a : Classes H) :
    k ≤ classField k a := (classField_isLeast k a).1.1

theorem classField_form (k : Subfield ℂ) (a : Classes H) :
    Descent.HasForm (classField k a) a := (classField_isLeast k a).1.2.2

theorem classField_le_iff_zero [IsAlgClosed L] (hk : k ≤ L) :
    classField k a ≤ L ↔ count L a = 0 := by
  rw [classField_le_iff hk,count_zero,(closed_iff _).mp inferInstance]

theorem Fixes.class_of_form {σ : ℂ ≃+* ℂ} {B : Set ℂ} (h : Fixes L B σ)
    (hf : Descent.HasForm L a) : twistOrder σ H a = a := by
  obtain ⟨C,_,hc,hs⟩ := form_parameters hf L
  have h' : Fixes L C σ := ⟨h.1,fun z hz ↦ h.1 _ (hc hz)⟩
  have he := encodes_rep a
  exact (twist_encodes σ he).unique
    (encodes_iff_tables.mpr (hs σ h' _ (encodes_iff_tables.mp he)))

theorem Fixes.classField_fixed {σ : ℂ ≃+* ℂ} {B : Set ℂ}
    (h : Fixes (classField k a) B σ) : twistOrder σ H a = a :=
  h.class_of_form (classField_form _ _)

end FiniteHilbert.Parameters
