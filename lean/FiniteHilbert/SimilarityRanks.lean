import FiniteHilbert.RankInduction

/-! Shifted ranks through the dimension form a complete similarity invariant. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Operator

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {t s : K}

theorem equal_rank (u : U ≃ₗ[K] V) {v : U →ₗ[K] V} (hv : Function.Surjective v)
    (he : ∀ x, u (T x) = S (v x)) :
    finrank K (range T) = finrank K (range S) := by
  have hm : u.toLinearMap.comp T = S.comp v := LinearMap.ext he
  rw [← u.finrank_map_eq,← range_comp,hm,range_comp_of_range_eq_top _ (range_eq_top.mpr hv)]

theorem equal_powers {u : U ≃ₗ[K] V} (h : ∀ x, u (T x) = S (u x))
    (j : ℕ) (x : U) : u ((T ^ j) x) = (S ^ j) (u x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,h,ih]

theorem Similar.ranks_eq (h : Similar T S) (s : K) (j : ℕ) :
    ranks T s j = ranks S s j := by
  obtain ⟨u,hu⟩ := h
  have he (x : U) : u (shift T s x) = shift S s (u x) := by
    rw [shift_apply,shift_apply,map_sub,map_smul,hu]
  exact equal_rank u (v := u.toLinearMap) u.surjective (equal_powers he j)

variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem similar_iff [IsAlgClosed K] : Similar T S ↔ SameRanks T S := by
  refine ⟨fun h ↦ ⟨?_,fun s j _ _ ↦ h.ranks_eq s j⟩,SameRanks.similar⟩
  obtain ⟨e,_⟩ := h
  exact e.finrank_eq

end FiniteHilbert.Operator
