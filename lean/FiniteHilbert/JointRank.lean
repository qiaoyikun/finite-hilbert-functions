import FiniteHilbert.JointParameters

/-!
# Joint rank of a finite family of unmarked classes

Minimum tables can be chosen independently on every entry and
realize all the minima at once, for all finite subsets of indices.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {ι : Type*} {H : HF} {k : Subfield ℂ} {I J : Set ι}
  {f : ι → Classes H} {x : ι → Table H}

/-- Coordinate entries used by the tables at the selected indices. -/
def entries (x : ι → Table H) (I : Set ι) : Set ℂ :=
  ⋃ i ∈ I, Set.range (x i)

theorem entries_finite (x : ι → Table H) (hI : I.Finite) : (entries x I).Finite :=
  hI.biUnion fun _ _ ↦ Set.finite_range _

theorem entries_mono (x : ι → Table H) (h : I ⊆ J) : entries x I ⊆ entries x J :=
  Set.iUnion₂_subset fun _ hi ↦ Set.subset_biUnion_of_mem (u := fun i ↦ Set.range (x i)) (h hi)

theorem range_subset_entries (x : ι → Table H) {i : ι} (hi : i ∈ I) :
    Set.range (x i) ⊆ entries x I := Set.subset_biUnion_of_mem (u := fun i ↦ Set.range (x i)) hi

def jointRanks (k : Subfield ℂ) (f : ι → Classes H) (I : Set ι) : Set ℕ :=
  {n | ∃ x : ι → Table H, (∀ i ∈ I, x i ∈ tablesOf (f i)) ∧ trSize k (entries x I) = n}

def jointRank (k : Subfield ℂ) (f : ι → Classes H) (I : Set ι) := sInf (jointRanks k f I)

theorem joint_least_of_minimum (hI : I.Finite) (hx : ∀ i ∈ I, MinimumTable k (f i) (x i)) :
    IsLeast (jointRanks k f I) (trSize k (entries x I)) := by
  refine ⟨⟨x,fun i hi ↦ (hx i hi).mem,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  apply trSize_le_of_subset k (entries_finite y hI)
  exact Set.iUnion₂_subset fun i hi _ h ↦ fieldOf_mono k (range_subset_entries y hi)
    ((hx i hi).small _ (hy i hi) h)

theorem jointRank_eq (hI : I.Finite) (hx : ∀ i, MinimumTable k (f i) (x i)) :
    jointRank k f I = trSize k (entries x I) :=
  (joint_least_of_minimum hI fun i _ ↦ hx i).csInf_eq

theorem jointRank_isLeast (k : Subfield ℂ) (f : ι → Classes H) (hI : I.Finite) :
    IsLeast (jointRanks k f I) (jointRank k f I) := by
  choose x hx using fun i ↦ minimum_table k (f i)
  rw [jointRank_eq hI hx]
  exact joint_least_of_minimum hI fun i _ ↦ hx i

theorem jointRank_mono (k : Subfield ℂ) (f : ι → Classes H)
    (hJ : J.Finite) (h : I ⊆ J) : jointRank k f I ≤ jointRank k f J := by
  choose x hx using fun i ↦ minimum_table k (f i)
  rw [jointRank_eq (hJ.subset h) hx,jointRank_eq hJ hx]
  exact trSize_mono k (entries_finite x hJ) (entries_mono x h)


@[simp] theorem jointRank_empty (k : Subfield ℂ) (f : ι → Classes H) :
    jointRank k f ∅ = 0 := by
  choose x hx using fun i ↦ minimum_table k (f i)
  simp only [jointRank_eq Set.finite_empty hx,entries,Set.biUnion_empty,trSize_empty]

@[simp] theorem jointRank_singleton (k : Subfield ℂ) (f : ι → Classes H)
    (i : ι) : jointRank k f {i} = count k (f i) := by
  choose x hx using fun i ↦ minimum_table k (f i)
  rw [jointRank_eq (Set.finite_singleton i) hx,entries,Set.biUnion_singleton,(hx i).rank]

theorem jointRank_pair (k : Subfield ℂ) (f : ι → Classes H)
    (i j : ι) : jointRank k f {i,j} = count k (f i) + count (classField k (f i)) (f j) := by
  choose x hx using fun i ↦ minimum_table k (f i)
  rw [jointRank_eq ((Set.finite_singleton j).insert i) hx,entries,Set.biUnion_insert,
    Set.biUnion_singleton,(hx i).joint (hx j)]

end FiniteHilbert.Parameters
