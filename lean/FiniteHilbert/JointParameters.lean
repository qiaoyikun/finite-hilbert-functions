import FiniteHilbert.ClassField

/-!
# The number of parameters of a pair of classes

The two Hilbert functions need not agree. Both entries may be
minimized independently, including after enlarging the base.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {k L : Subfield ℂ} {H G : HF} {a : Classes H} {b : Classes G}
  {x : Table H} {y : Table G}

theorem MinimumTable.extend (hx : MinimumTable k a x) (h : k ≤ L) :
    MinimumTable L a x := by
  refine ⟨hx.mem,fun z hz ↦ ?_⟩
  rw [fieldOf_over h]
  exact fun _ hu ↦ fieldOf_mono k Set.subset_union_right (hx.small z hz hu)

theorem classField_mono (h : k ≤ L) (a : Classes H) :
    classField k a ≤ classField L a :=
  (classField_le_iff (h.trans (base_le_classField L a))).mpr (classField_form L a)

theorem MinimumTable.joint (hx : MinimumTable k a x) (hy : MinimumTable k b y) :
    count k a + count (classField k a) b = trSize k (Set.range x ∪ Set.range y) := by
  have he := (hy.extend (base_le_classField k a)).rank
  rw [← he,← hx.rank,hx.classField_eq,trSize_tower k (Set.finite_range x) (Set.finite_range y)]

theorem joint_comm (k : Subfield ℂ) (a : Classes H) (b : Classes G) :
    count k a + count (classField k a) b = count k b + count (classField k b) a := by
  obtain ⟨x,hx⟩ := minimum_table k a
  obtain ⟨y,hy⟩ := minimum_table k b
  rw [hx.joint hy,hy.joint hx,Set.union_comm]

theorem joint_isLeast (k : Subfield ℂ) (a : Classes H) (b : Classes G) :
    IsLeast {m | ∃ x ∈ tablesOf a, ∃ y ∈ tablesOf b, trSize k (Set.range x ∪ Set.range y) = m}
      (count k a + count (classField k a) b) := by
  obtain ⟨x,hx⟩ := minimum_table k a
  obtain ⟨y,hy⟩ := minimum_table k b
  rw [hx.joint hy]
  refine ⟨⟨x,hx.mem,y,hy.mem,rfl⟩,?_⟩
  rintro _ ⟨u,hu,v,hv,rfl⟩
  apply (hy.rank_le hv (Set.finite_range x)).trans
  rw [Set.union_comm,Set.union_comm (Set.range u)]
  exact hx.rank_le hu (Set.finite_range v)

theorem count_le_joint (k : Subfield ℂ) (a : Classes H) (b : Classes G) :
    count k b ≤ count k a + count (classField k a) b := by
  rw [joint_comm]
  exact Nat.le_add_right _ _

theorem relative_zero_iff (k : Subfield ℂ) (a : Classes H) (b : Classes G) :
    count (classField k a) b = 0 ↔ classField k b ≤ classField k a :=
  (classField_le_iff_zero (base_le_classField k a)).symm

end FiniteHilbert.Parameters
