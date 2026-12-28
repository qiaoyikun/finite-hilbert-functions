import FiniteHilbert.SegreStep

/-! Realizing a one-entry list over the ground field. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K : Type*} [Field K] {m : ℕ}
variable {s t : K}

def jordan (t : K) (m : ℕ) : End K (Fin m → K) := step K m + t • 1

theorem jordan_shift (t : K) (m : ℕ) : shift (jordan t m) t = step K m :=
  add_sub_cancel_right _ _

theorem jordan_injective (hs : s ≠ t) (m : ℕ) : Function.Injective (shift (jordan t m) s) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have he : step K m x = (s-t) • x := by
    rw [shift_apply,jordan,add_apply,smul_apply,End.one_apply,sub_eq_zero] at hx
    rw [sub_smul]
    exact eq_sub_of_add_eq hx
  have hp (j : ℕ) : (step K m ^ j) x = (s-t)^j • x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',End.mul_apply,ih,map_smul,he,smul_smul,pow_succ]
  exact (smul_eq_zero.mp ((hp m).symm.trans (step_nil x))).resolve_left
    (pow_ne_zero _ (sub_ne_zero.mpr hs))

theorem jordan_record (t : K) (hm : 0 < m) : Records (jordan t m) [(t,m)] := by
  refine ⟨by simp [hm],by simp,fun s j ↦ ?_⟩
  by_cases hs : s = t
  · subst s
    rw [jordan_shift,step_nullity]
    simp
  have hi : Function.Injective (shift (jordan t m) s ^ j) := by
    intro x y h
    rw [End.pow_apply,End.pow_apply] at h
    exact (jordan_injective hs m).iterate j h
  rw [ker_eq_bot.mpr hi]
  simp [Ne.symm hs]

end FiniteHilbert.Segre
