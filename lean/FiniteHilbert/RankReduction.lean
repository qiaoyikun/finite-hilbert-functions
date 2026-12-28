import FiniteHilbert.ShiftImage
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! The finite rank test passes to the image at any eigenvalue. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Operator

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {t s : K}

variable [FiniteDimensional K U] [FiniteDimensional K V]

structure SameRanks (T : End K U) (S : End K V) : Prop where
  dims : finrank K U = finrank K V
  test : ∀ (t : K) (m : ℕ), 1 ≤ m → m ≤ finrank K U → ranks T t m = ranks S t m

theorem SameRanks.nullities (h : SameRanks T S) (t : K)
    {m : ℕ} (hp : 1 ≤ m) (hm : m ≤ finrank K U) :
    finrank K (ker (shift T t ^ m)) = finrank K (ker (shift S t ^ m)) := by
  have he := h.test t m hp hm
  unfold ranks at he
  have h₁ := (shift T t ^ m).finrank_range_add_finrank_ker
  rw [he,h.dims,← (shift S t ^ m).finrank_range_add_finrank_ker] at h₁
  exact Nat.add_left_cancel h₁

theorem SameRanks.smaller (h : SameRanks T S)
    (ht : finrank K (range (shift T t)) < finrank K U) :
    SameRanks (part T t) (part S t) := by
  have hd : finrank K (range (shift T t)) = finrank K (range (shift S t)) := by
    simpa only [ranks,pow_one] using h.test t 1 le_rfl (by omega)
  refine ⟨hd,fun s m hp hm ↦ ?_⟩
  by_cases he : s = t
  · subst s
    rw [part_same,part_same]
    exact h.test _ _ (by omega) (by omega)
  have h₁ := (shift (part T t) s ^ m).finrank_range_add_finrank_ker
  have h₂ := (shift (part S t) s ^ m).finrank_range_add_finrank_ker
  rw [hd,← h₂,part_other T he,part_other S he,h.nullities s hp (hm.trans ht.le)] at h₁
  exact Nat.add_right_cancel h₁

theorem smaller_image [IsAlgClosed K] [Nontrivial U] (T : End K U) :
    ∃ t : K, finrank K (range (shift T t)) < finrank K U := by
  obtain ⟨t,ht⟩ := T.exists_eigenvalue
  obtain ⟨x,hx⟩ := ht.exists_hasEigenvector
  refine ⟨t,Submodule.finrank_lt ?_⟩
  intro hr
  have hi := LinearMap.injective_iff_surjective.mpr (range_eq_top.mp hr)
  exact hx.2 (hi (by rw [shift_apply,hx.apply_eq_smul,sub_self,map_zero]))

end FiniteHilbert.Operator
