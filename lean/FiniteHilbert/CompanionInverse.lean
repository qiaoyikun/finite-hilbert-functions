import FiniteHilbert.CompanionChart

/-! Inverse parameter changes, with all poles and coincident values tracked. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {c s u : Vec 4} {A B : Vec 2} {w x y : ℂ}

def fromSlope (x : ℂ) := x/(2-x)

theorem from_ne (h : x ≠ 2) : fromSlope x ≠ -1 := by
  rw [fromSlope,ne_eq,div_eq_iff (sub_ne_zero.mpr h.symm)]
  intro e
  apply one_ne_zero (α := ℂ)
  linear_combination e/2

theorem to_from (h : x ≠ 2) : toSlope (fromSlope x) = x := by
  rw [toSlope,if_neg (from_ne h)]
  have hp : 1+fromSlope x ≠ 0 := by
    rw [add_comm]
    exact mt eq_neg_of_add_eq_zero_left (from_ne h)
  rw [div_eq_iff hp,fromSlope]
  have hn := sub_ne_zero.mpr h.symm
  field_simp
  ring

theorem to_ne (w : ℂ) : toSlope w ≠ 2 := by
  rw [toSlope]
  split
  · norm_num
  rename_i h
  have hn : 1+w ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left h
  rw [ne_eq,div_eq_iff hn]
  intro e
  apply one_ne_zero (α := ℂ)
  linear_combination -e/2

theorem from_to (h : w ≠ -1) : fromSlope (toSlope w) = w := by
  rw [fromSlope,div_eq_iff (sub_ne_zero.mpr (to_ne w).symm),toSlope,if_neg h]
  have hn : 1+w ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left h
  field_simp
  ring

theorem to_good (w : ℂ) : Good (toSlope w) ↔ w ≠ 0 ∧ w ≠ 1 := by
  by_cases h : w = -1
  · subst w; norm_num [toSlope,Good]
  refine ⟨fun hg ↦ ⟨fun h₀ ↦ hg.1 ?_,fun h₁ ↦ hg.2.1 ?_⟩,fun hw ↦ ?_⟩
  · norm_num [h₀,toSlope]
  · norm_num [h₁,toSlope]
  refine ⟨fun h₀ ↦ hw.1 ?_,fun h₁ ↦ hw.2 ?_,to_ne _⟩
  · rw [← from_to h,h₀]; norm_num [fromSlope]
  rw [← from_to h,h₁]; norm_num [fromSlope]

end FiniteHilbert.Segre.Four.Chart
