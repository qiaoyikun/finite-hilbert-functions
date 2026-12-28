import FiniteHilbert.JointRank
import FiniteHilbert.TableSpectrum

/-!
# Independent changes of basis in a tuple

Over a finite set containing the coefficients of representatives of
all the classes, the ranks of new representatives fill the interval
up to the sum of the orbit dimensions, subject to the ambient bound.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {ι : Type*} {H : HF} {B : Set ℂ} {a : Classes H}
  (k : Subfield ℂ) (f : ι → Classes H)

theorem entries_insert (x : ι → Table H) (i : ι) (I : Set ι) :
    B ∪ entries x (insert i I) = (B ∪ entries x I) ∪ Set.range (x i) := by
  rw [entries,Set.biUnion_insert,Set.union_comm (Set.range _),Set.union_assoc]
  rfl

theorem entries_update [DecidableEq ι] (x : ι → Table H) (y : Table H)
    {i : ι} {I : Set ι} (hi : i ∉ I) :
    entries (Function.update x i y) I = entries x I := by
  unfold entries
  exact Set.iUnion_congr fun j ↦ Set.iUnion_congr fun hj ↦ by
    rw [Function.update_of_ne (show j ≠ i from fun he ↦ hi (he ▸ hj))]


/-- All possible increments over a fixed finite set of defining coefficients. -/
theorem sum_increments_over (I : Finset ι) (hB : B.Finite)
    (hf : ∀ i ∈ I, ∃ x ∈ tablesOf (f i), Set.range x ⊆ B) (r : ℕ) :
    (∃ x : ι → Table H, (∀ i ∈ I, x i ∈ tablesOf (f i)) ∧
      trSize k (B ∪ entries x ↑I) = trSize k B + r) ↔
      r ≤ ∑ i ∈ I, orbitDimension (f i) ∧ Available k (trSize k B + r) := by
  classical
  induction I using Finset.induction_on generalizing r with
  | empty =>
    by_cases hr : r = 0
    · simp [hr,entries,trSize_available k hB]
    simp [entries,hr]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.coe_insert]
    have hi' : i ∉ (I : Set ι) := hi
    have hI := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have he (x : ι → Table H) := table_increments_over k (hB.union (entries_finite x I.finite_toSet))
      (show ∃ y ∈ tablesOf (f i), Set.range y ⊆ B ∪ entries x ↑I from by
        obtain ⟨y,hy,hb⟩ := hf i (Finset.mem_insert_self _ _)
        exact ⟨y,hy,hb.trans Set.subset_union_left⟩)
    constructor
    · rintro ⟨x,hx,hr⟩
      obtain ⟨ht,_⟩ := (he x _).mpr ⟨x i,hx i (Finset.mem_insert_self _ _),rfl⟩
      have hl := trSize_mono k (hB.union (entries_finite x I.finite_toSet)) Set.subset_union_left
      obtain ⟨hu,_⟩ := (hI (trSize k (B ∪ entries x ↑I) - trSize k B)).mp
        ⟨x,fun j hj ↦ hx j (Finset.mem_insert_of_mem hj),(Nat.add_sub_of_le hl).symm⟩
      refine ⟨?_,hr ▸ trSize_available k (hB.union (entries_finite x (I.finite_toSet.insert i)))⟩
      rw [entries_insert,← rankAt_add k (hB.union (entries_finite x I.finite_toSet))] at hr
      omega
    rintro ⟨hr,hav⟩
    obtain ⟨x,hx,hc⟩ := (hI (r - orbitDimension (f i))).mpr
      ⟨by omega,hav.mono (by omega)⟩
    obtain ⟨y,hy,hd⟩ := (he x (min r (orbitDimension (f i)))).mp
      ⟨min_le_right _ _,hav.mono (by omega)⟩
    refine ⟨Function.update x i y,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rwa [Function.update_self]
      rw [Function.update_of_ne (show j ≠ i from fun h ↦ hi (h ▸ hj))]
      exact hx j hj
    rw [entries_insert,Function.update_self,entries_update x y hi',
      ← rankAt_add k (hB.union (entries_finite x I.finite_toSet)),hd,hc]
    omega

theorem sum_increments [Countable k] (I : Finset ι) (hB : B.Finite)
    (hf : ∀ i ∈ I, ∃ x ∈ tablesOf (f i), Set.range x ⊆ B) (r : ℕ) :
    (∃ x : ι → Table H, (∀ i ∈ I, x i ∈ tablesOf (f i)) ∧
      trSize k (B ∪ entries x ↑I) = trSize k B + r) ↔ r ≤ ∑ i ∈ I, orbitDimension (f i) := by
  rw [sum_increments_over k f I hB hf, and_iff_left (available_countable k _)]

end FiniteHilbert.Parameters
