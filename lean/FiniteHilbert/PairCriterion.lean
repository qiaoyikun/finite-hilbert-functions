import FiniteHilbert.PairCoordinates

/-!
# The exact moving-pair criterion

A linear operator moves a k-plane to an independent k-plane if
and only if 2k ≤ n and every scalar shift has rank at least k.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}

variable [FiniteDimensional ℂ V] {k : ℕ}

theorem Moves.range_bound (h : Moves A U) :
    finrank ℂ U ≤ finrank ℂ (LinearMap.range A) := by
  have hi : Function.Injective (A.comp U.subtype) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    exact Subtype.ext (h u.val u.property ((show A u.val = 0 from hu).symm ▸ U.zero_mem))
  rw [← LinearMap.finrank_range_of_inj hi]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

theorem plane_iff : HasPlane A k ↔ 2*k ≤ finrank ℂ V ∧
    ∀ t : ℂ, k ≤ finrank ℂ (LinearMap.range (A - t • 1)) := by
  constructor
  · rintro ⟨W,hw,rfl⟩
    exact ⟨hw.union_rank.symm.trans_le (Submodule.finrank_le _),fun t ↦ (hw.shift t).range_bound⟩
  rintro ⟨hd,hr⟩
  induction k with
  | zero =>
    exact ⟨⊥,fun _ hx _ ↦ hx,finrank_bot _ _⟩
  | succ k ih =>
    obtain ⟨W,hw,hW⟩ := ih (by omega) (fun t ↦ le_trans (Nat.le_succ _) (hr t))
    by_contra hm
    obtain ⟨t,ht⟩ := hw.shift_rank (by omega) (by rwa [hW])
    have := hr t
    omega

theorem missing_plane (hd : 2*k ≤ finrank ℂ V) (hm : ¬ HasPlane A k) :
    ∃ t : ℂ, finrank ℂ V < finrank ℂ (A.eigenspace t) + k := by
  rw [plane_iff] at hm
  have := not_and.mp hm hd
  push_neg at this
  obtain ⟨t,ht⟩ := this
  refine ⟨t,?_⟩
  rw [Module.End.eigenspace_def]
  have := (A - t • 1).finrank_range_add_finrank_ker
  omega

end FiniteHilbert.Terminal.Cubic
