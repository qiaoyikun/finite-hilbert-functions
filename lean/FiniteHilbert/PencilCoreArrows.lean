import FiniteHilbert.PencilCoreMap
import FiniteHilbert.EssentialLimit
import FiniteHilbert.TwoSections
import FiniteHilbert.OpenSections
import FiniteHilbert.TwinMerge
import FiniteHilbert.TwinSplit
import FiniteHilbert.TripleMerge
import FiniteHilbert.SimpleCollision
import FiniteHilbert.FourMerge
import FiniteHilbert.SplitTriple

/-! Positive comparisons on the twenty-one fixed vertices and the entire moving family. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

theorem regular_step (i : Fin 12) (j : Fin 21)
    (h : j ∈ coreOrder.children (reg i)) : fixed j ≤ fixed (reg i) := by
  rw [fixed_reg]
  fin_cases i
  · change j ∈ [1,2,3] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    exacts [merge01,merge02,split03]
  · change j ∈ [4,5] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    exacts [merge14,split15]
  · change j ∈ [4,6] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    exacts [merge24,split26]
  · change j ∈ [5,6] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    exacts [merge35,merge36]
  · change j ∈ [7] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    exact split47
  · change j ∈ [7,9] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    exacts [merge57,split59]
  · change j ∈ [7,8] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    exacts [merge67,split68]
  · change j ∈ [10,12,13] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    exacts [splitSeven,seven_D,seven_open]
  · change j ∈ [10,13] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    exacts [mergeEight,eight_open]
  · change j ∈ [11] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    exact mergeNine
  · change j ∈ [11,14] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    exacts [splitTen,ten_second]
  · change j ∈ [15] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    exact eleven_third

theorem core_step (i j : Fin 21) (h : j ∈ coreOrder.children i) :
    fixed j ≤ fixed i := by
  rcases cases_core i with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact regular_step k j h
  exact sing_step h

theorem core_mono : Monotone fun v : coreOrder.Vertex ↦ fixed v.idx := by
  intro a b h
  have hp := (reach_iff b a).mpr h
  clear h
  induction hp with
  | refl => exact le_rfl
  | tail _ hh ih => exact (core_step _ _ ((coreOrder.edge_iff _ _).mp hh)).trans ih

theorem core_le {i j : Fin 21} (h : Under i j) : fixed i ≤ fixed j :=
  core_mono ((under_iff _ _).mp h)

theorem core_lt {i j : Fin 21} (h : i ∈ coreOrder.below j) : fixed i < fixed j :=
  lt_of_le_of_ne (core_le (.inr h)) fun he ↦ (coreOrder.sorted _ _ h).ne (fixed_inj he.symm)

theorem cone_le {i : Fin 21} (h : Under i 1) (s : Parameter) : fixed i ≤ generic s :=
  (core_le h).trans (generic_to_one s)

end FiniteHilbert.Segre.Four
