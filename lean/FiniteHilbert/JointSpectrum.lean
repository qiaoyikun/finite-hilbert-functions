import FiniteHilbert.TableIncrements
import FiniteHilbert.JointInequality

/-!
# The full spectrum of table ranks in a tuple of orbits

The joint rank counts parameters of the unmarked classes. All remaining
parameters can be introduced by independent changes of basis.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {ι : Type*} {H : HF} (k : Subfield ℂ) (f : ι → Classes H)

/-- Minimum tables add no rank to any tuple representing the same classes. -/
theorem minimum_absorbed {I : Set ι} (hI : I.Finite) {x y : ι → Table H}
    (hx : ∀ i, MinimumTable k (f i) (x i))
    (hy : ∀ i ∈ I, y i ∈ tablesOf (f i)) :
    trSize k (entries x I ∪ entries y I) = trSize k (entries y I) := by
  apply le_antisymm
  · apply trSize_le_of_subset k (entries_finite y hI)
    refine Set.union_subset ?_ (subset_fieldOf k _)
    exact Set.iUnion₂_subset fun i hi _ h ↦ fieldOf_mono k (range_subset_entries y hi)
      ((hx i).small _ (hy i hi) h)
  exact trSize_mono k ((entries_finite x hI).union (entries_finite y hI)) Set.subset_union_right

theorem joint_spectrum_over (I : Finset ι) (n : ℕ) :
    n ∈ jointRanks k f ↑I ↔ n ∈ Set.Icc (jointRank k f ↑I)
      (jointRank k f ↑I + ∑ i ∈ I, orbitDimension (f i)) ∧ Available k n := by
  choose x hx using fun i ↦ minimum_table k (f i)
  have hI := I.finite_toSet
  have hs := sum_increments_over k f I (entries_finite x hI)
    (fun i hi ↦ ⟨_,(hx i).mem,range_subset_entries x hi⟩)
  rw [Set.mem_Icc,jointRank_eq hI hx]
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hl := (joint_least_of_minimum hI (fun i _ ↦ hx i)).2
      (show trSize k (entries y ↑I) ∈ jointRanks k f ↑I from ⟨y,hy,rfl⟩)
    obtain ⟨hu,_⟩ := (hs (trSize k (entries y ↑I) - trSize k (entries x ↑I))).mp
      ⟨y,hy,by rw [minimum_absorbed k f hI hx hy,Nat.add_sub_of_le hl]⟩
    exact ⟨⟨hl,by omega⟩,trSize_available k (entries_finite y hI)⟩
  rintro ⟨⟨hl,hu⟩,hav⟩
  obtain ⟨y,hy,hr⟩ := (hs (n-trSize k (entries x ↑I))).mpr
    ⟨by omega,by rwa [Nat.add_sub_of_le hl]⟩
  rw [minimum_absorbed k f hI hx hy,Nat.add_sub_of_le hl] at hr
  exact ⟨y,hy,hr⟩

theorem joint_spectrum [Countable k] (I : Finset ι) :
    jointRanks k f ↑I = Set.Icc (jointRank k f ↑I)
      (jointRank k f ↑I + ∑ i ∈ I, orbitDimension (f i)) := by
  ext n
  rw [joint_spectrum_over, and_iff_left (available_countable k n)]

theorem jointRank_le_sum (I : Finset ι) :
    jointRank k f ↑I ≤ ∑ i ∈ I, count k (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.coe_insert]
    have hs := jointRank_submod k f (Set.finite_singleton i) I.finite_toSet
    rw [Set.singleton_union,jointRank_singleton] at hs
    omega

theorem jointRank_zero_iff {I : Set ι} (hI : I.Finite) :
    jointRank k f I = 0 ↔ ∀ i ∈ I, count k (f i) = 0 := by
  constructor
  · intro h i hi
    have ht := jointRank_mono k f hI (Set.singleton_subset_iff.mpr hi)
    rw [jointRank_singleton,h] at ht
    exact Nat.eq_zero_of_le_zero ht
  intro h
  have ht := jointRank_le_sum k f hI.toFinset
  rw [Set.Finite.coe_toFinset,Finset.sum_eq_zero (fun i hi ↦ h i ((Set.Finite.mem_toFinset _).mp hi))]
    at ht
  exact Nat.eq_zero_of_le_zero ht

end FiniteHilbert.Parameters
