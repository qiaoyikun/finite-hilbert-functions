import FiniteHilbert.SegreBlocks

/-! Recovering all block lengths by induction on the image of one shift. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U]
variable {T : End K U} {L : Blocks K} {s t : K}
variable [FiniteDimensional K U]

theorem ker_part_le (T : End K U) (t : K) :
    finrank K (ker (shift (part T t) t)) ≤ finrank K (ker (shift T t)) := by
  rw [← Submodule.finrank_map_subtype_eq (range (shift T t))]
  apply Submodule.finrank_mono
  rintro _ ⟨x,hx,rfl⟩
  change shift (part T t) t x = 0 at hx
  rw [shifted_part] at hx
  exact mem_ker.mpr (congrArg Subtype.val hx)

theorem ker_part_sum (T : End K U) (t : K) (j : ℕ) :
    finrank K (ker (shift T t ^ (j+1))) =
      finrank K (ker (shift T t)) + finrank K (ker (shift (part T t) t ^ j)) := by
  have h := part_same T t j
  unfold ranks at h
  have := (shift (part T t) t ^ j).finrank_range_add_finrank_ker
  have := (shift T t ^ (j+1)).finrank_range_add_finrank_ker
  have := (shift T t).finrank_range_add_finrank_ker
  omega

theorem Records.grow_at (h : Records (part T t) L) :
    Records T (grow t L ++ ones t (finrank K (ker (shift T t)) - profile L t 1)) := by
  have hn : profile L t 1 ≤ finrank K (ker (shift T t)) := by
    rw [h.eqn,pow_one]
    exact ker_part_le T t
  refine ⟨(valid_append ..).mpr ⟨grow_valid _ h.pos,valid_ones _ _⟩,?_,?_⟩
  · rw [size_append,grow_size _ h.pos,size_ones,h.dim]
    have := (shift T t).finrank_range_add_finrank_ker
    omega
  intro s j
  cases j with
  | zero =>
    rw [profile_zero,pow_zero,show ker (1 : End K U) = ⊥ from ker_eq_bot.mpr Function.injective_id]
    simp
  | succ j =>
    rw [profile_append,profile_ones]
    by_cases he : s = t
    · subst s
      rw [grow_same _ h.pos,if_pos rfl,ker_part_sum,← h.eqn]
      omega
    rw [grow_other he,if_neg (Ne.symm he),add_zero,h.eqn,part_other T he]

theorem record [IsAlgClosed K] (T : End K U) : ∃ L : Blocks K, Records T L := by
  induction hd : finrank K U using Nat.strong_induction_on generalizing U with
  | h n ih =>
    rcases subsingleton_or_nontrivial U with hu|hu
    · refine ⟨[],valid_nil,(finrank_zero_iff.mpr hu).symm,fun s j ↦ ?_⟩
      exact (finrank_zero_iff.mpr inferInstance).symm
    obtain ⟨t,ht⟩ := smaller_image T
    obtain ⟨L,h⟩ := ih _ (ht.trans_eq hd) (part T t) rfl
    exact ⟨_,h.grow_at⟩

end FiniteHilbert.Segre
