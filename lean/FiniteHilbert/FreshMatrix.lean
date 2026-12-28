import FiniteHilbert.GenericFrame
import FiniteHilbert.FlowMatrix

/-!
# A nonscalar matrix with independent entries in a linear subspace
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {k : Subfield ℂ} [Countable k] {B : Set ℂ}
variable {r : ℕ}

variable {n : ℕ}

def entries (T : Square n) : Set ℂ := Set.range (Function.uncurry T)

theorem entries_finite (T : Square n) : (entries T).Finite := Set.finite_range _

theorem scalar_rank_bound (k : Subfield ℂ) (hB : B.Finite) {T : Square n} (ht : Scalar T) :
    trSize k (B ∪ entries T) ≤ trSize k B + 1 := by
  obtain ⟨c,hc⟩ := ht
  refine (trSize_le_of_subset k (hB.insert c) ?_).trans (trSize_insert k hB c)
  rintro x (hx|⟨⟨i,j⟩,rfl⟩)
  · exact subset_fieldOf k _ (Set.mem_insert_of_mem _ hx)
  change T i j ∈ fieldOf k (insert c B)
  simp only [hc,basisVector,Pi.smul_apply,Pi.single_apply]
  split
  · simpa using (subset_fieldOf k (insert c B) (Set.mem_insert c B))
  rw [smul_zero]
  exact (fieldOf k _).zero_mem

theorem fresh_matrix (k : Subfield ℂ) [Countable k] (hB : B.Finite)
    (S : Submodule ℂ (Square n)) (hs : 1 < finrank ℂ S) :
    ∃ T ∈ S, ¬ Scalar T ∧
      trSize k B + finrank ℂ S ≤ trSize k (B ∪ entries T) := by
  let f : S →ₗ[ℂ] (Fin n × Fin n → ℂ) :=
    { toFun := fun t ↦ Function.uncurry t.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective f := fun t u h ↦
    Subtype.ext (funext fun i ↦ funext fun j ↦ congrFun h (i,j))
  obtain ⟨t,j,h⟩ := independent_vector k hB f hi
  have hl : trSize k B + finrank ℂ S ≤ trSize k (B ∪ entries t.val) := by
    rw [← h]
    apply trSize_mono k (hB.union (entries_finite _))
    exact Set.union_subset_union_right _ (fun _ ⟨i,he⟩ ↦ ⟨j i,he⟩)
  refine ⟨t.val,t.property,?_,hl⟩
  intro hc
  have := scalar_rank_bound k hB hc
  omega

end FiniteHilbert.Terminal.Flow
