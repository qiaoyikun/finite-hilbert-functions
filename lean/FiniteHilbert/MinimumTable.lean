import FiniteHilbert.DefinedWitness

/-!
# Minimum coordinates of a class

A table on a finite section over the base field is algebraic over
every other table of its class. This gives a single choice that
minimizes the number of parameters after adding any further finite
list of parameters to the base.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {k : Subfield ℂ} {a : Classes H} {x y : Table H} {B C : Set ℂ}

/-- The entries of a minimum table are algebraic over the entries
of every other radical table of the same algebra. -/
structure MinimumTable (k : Subfield ℂ) (a : Classes H) (x : Table H) : Prop where
  mem : x ∈ tablesOf a
  small : ∀ y ∈ tablesOf a, Set.range x ⊆ fieldOf k (Set.range y)

theorem rel_table (k : Subfield ℂ) (hx : x ∈ tablesOf a) :
    rel (radicalDim H) x = tablesOf a :=
  (law_invariant k _).same _ _ hx

theorem minimum_table (k : Subfield ℂ) (a : Classes H) :
    ∃ x, MinimumTable k a x := by
  obtain ⟨_,ht,x,hx,ha,_⟩ := representative k (a := a) (j := orbitDimension a) rfl
  refine ⟨x,ha,fun y hy ↦ ?_⟩
  have he := (law_invariant k _).over_point y
  rw [rel_table k hy] at he
  exact coordinates_algebraic he ht.stable (ht.finite _) ⟨ha,hx⟩


theorem fieldOf_le (h : B ⊆ fieldOf k C) : fieldOf k B ≤ fieldOf k C := by
  change (fieldOf k B : Set ℂ) ⊆ fieldOf k C
  rw [fieldOf_eq,fieldOf_eq]
  rw [fieldOf_eq] at h
  exact Matroid.closure_subset_closure_of_subset_closure h

theorem MinimumTable.field_le (hx : MinimumTable k a x) (hy : y ∈ tablesOf a) :
    fieldOf k (Set.range x) ≤ fieldOf k (Set.range y) :=
  fieldOf_le (hx.small _ hy)

theorem MinimumTable.rank_le (hx : MinimumTable k a x) (hy : y ∈ tablesOf a)
    (hB : B.Finite) :
    trSize k (B ∪ Set.range x) ≤ trSize k (B ∪ Set.range y) := by
  apply trSize_le_of_subset k (hB.union (Set.finite_range y))
  exact Set.union_subset (Set.subset_union_left.trans (subset_fieldOf k _))
    (fun _ h ↦ fieldOf_mono k Set.subset_union_right (hx.small _ hy h))

theorem MinimumTable.rank (hx : MinimumTable k a x) :
    trSize k (Set.range x) = count k a := by
  obtain ⟨y,hy,he⟩ := (count_isLeast k a).1
  exact le_antisymm ((trSize_le_of_subset k (Set.finite_range y) (hx.small y hy)).trans_eq he)
    (count_le_table k hx.mem)

theorem MinimumTable.add_rankAt (hx : MinimumTable k a x)
    (hy : y ∈ tablesOf a) :
    count k a + rankAt k (Set.range x) y = trSize k (Set.range y) := by
  rw [← hx.rank,rankAt_add k (Set.finite_range x)]
  exact le_antisymm (trSize_le_of_subset k (Set.finite_range y)
    (Set.union_subset (hx.small _ hy) (subset_fieldOf k _)))
    (trSize_mono k ((Set.finite_range x).union (Set.finite_range y)) Set.subset_union_right)

end FiniteHilbert.Parameters
