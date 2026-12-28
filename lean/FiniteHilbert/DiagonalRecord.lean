import FiniteHilbert.DiagonalKernels
import FiniteHilbert.SegrePatterns
import FiniteHilbert.ProfileSupport

/-! Record a diagonal operator and its distinct support without determinants. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Diagonal

open scoped Classical
open Four
variable {n j : ℕ} {u : Vec n} {t : ℂ} {x y : Classes [1,n,2]}

theorem size_singles (u : Vec n) : size (singles u) = n := by
  simp [size,singles,List.map_ofFn,List.sum_ofFn]

theorem profile_singles (u : Vec n) (t : ℂ) (hj : 0 < j) :
    profile (singles u) t j = Fintype.card {i // u i = t} := by
  rw [profile,singles,List.map_ofFn,List.sum_ofFn,Fintype.card_subtype,Finset.card_filter]
  simp only [Function.comp_apply,min_eq_right (show 1 ≤ j from hj)]

theorem record (u : Vec n) : Records (operator u) (singles u) := by
  refine ⟨?_,?_,fun t j ↦ ?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact Nat.zero_lt_one
  · rw [size_singles,finrank_pi,Fintype.card_fin]
  cases j with
  | zero =>
    rw [profile_zero,pow_zero]
    change 0 = finrank ℂ (ker (LinearMap.id (M := Vec n) (R := ℂ)))
    simp
  | succ j => rw [kernel_rank (Nat.succ_pos j),profile_singles _ _ (Nat.succ_pos j)]

theorem support (u : Vec n) : rootsOf (singles u) = Finset.univ.image u := by
  ext t
  simp [rootsOf,singles,List.map_ofFn,List.mem_ofFn]

theorem support_card (hu : Function.Injective u) : (rootsOf (singles u)).card = n := by
  rw [support,Finset.card_image_of_injective _ hu,Finset.card_univ,Fintype.card_fin]

theorem admissible (hn : 2 ≤ n) (hu : Function.Injective u) : Admissible (singles u) := by
  refine ⟨(record u).pos,fun t ↦ ?_⟩
  rw [size_singles,profile_singles u t one_pos]
  haveI : Subsingleton {i // u i = t} :=
    ⟨fun i k ↦ Subtype.ext (hu (i.property.trans k.property.symm))⟩
  exact lt_of_le_of_lt (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) (show 1 < n from hn)

end FiniteHilbert.Segre.Diagonal
