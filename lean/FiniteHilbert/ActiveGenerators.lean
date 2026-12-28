import FiniteHilbert.RestrictionOrder

/-! Counting the active generators by the rank of the first input. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace FiniteHilbert.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}
variable {a b : Classes [1,n,q]}

def activeDim (a : Classes [1,n,q]) := n + q - annDim (rep a).val

theorem tensor_rank (A : Projection n q) :
    finrank ℂ (LinearMap.range (tensor A)) + annDim (law A) = n + q := by
  let F := (tensor A).comp (front n q)
  have hr : LinearMap.range F = LinearMap.range (tensor A) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (show Function.Surjective (front n q) from fun x ↦ ⟨_,front_left n q x⟩))
  have hk : LinearMap.ker F = LinearMap.ker (law A) := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro h
      refine LinearMap.ext fun y ↦ ?_
      change tensor A (front n q x) = 0 at h
      rw [law_tensor,h,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
    · intro h
      refine LinearMap.ext fun y ↦ ?_
      apply right_injective n q
      have he := DFunLike.congr_fun h (left n q y)
      rw [law_tensor,front_left,LinearMap.zero_apply] at he
      rw [LinearMap.zero_apply,map_zero]
      exact he
  have he := F.finrank_range_add_finrank_ker
  rw [hr,hk] at he
  simpa only [annDim,Vec,finrank_pi,Fintype.card_fin] using he

theorem active_rank (ha : law A ∈ orbit a) :
    activeDim a = finrank ℂ (LinearMap.range (tensor A)) := by
  unfold activeDim
  rw [← annDim_orbit ha]
  exact Nat.sub_eq_of_eq_add (tensor_rank A).symm

theorem active_mono (h : a ≤ b) : activeDim a ≤ activeDim b :=
  Nat.sub_le_sub_left ((le_iff _ _).mp h).annDim_le _

theorem active_le (a : Classes [1,n,q]) : activeDim a ≤ n := by
  obtain ⟨A,h⟩ := projection_in_orbit a
  rw [active_rank h]
  exact (tensor A).finrank_range_le.trans_eq (by simp [Vec])

theorem active_full (ha : law A ∈ orbit a) :
    activeDim a = n ↔ Function.Injective (tensor A) := by
  rw [active_rank ha]
  have he := (tensor A).finrank_range_add_finrank_ker
  rw [show finrank ℂ (Vec n) = n by simp [Vec]] at he
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  omega

theorem le_restricts {A B : Projection n q} (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) :
    b ≤ a ↔ Restricts A B := by
  rw [restricts_iff,le_iff,degenerates_iff,degenerates_iff,
    lawOrbit_eq ha,lawOrbit_eq hb]

end FiniteHilbert.SymSq
