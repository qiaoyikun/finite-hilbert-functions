import FiniteHilbert.CompanionFibers

/-! Exact moving fibers of the law used by HilbertModality.Pencil. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {c s u : Vec 4} {A B : Vec 2} {w x y : ℂ} {t : Parameter}

theorem companion_count (t : Parameter) :
    (companionFiber t).Finite ∧ (companionFiber t).ncard =
      if t.val = none then 3 else if t.val = some 0 then 2 else 6 := by
  obtain ⟨hf,hc⟩ := fiber_count t
  rw [companion_fiber]
  by_cases h : t.val = none
  · rw [if_pos h,if_pos h]
    refine ⟨(hf.image _).insert _,?_⟩
    rw [Set.ncard_insert_of_notMem (from_avoids _) (hf.image _),
      Set.ncard_image_of_injOn (from_inj _),hc,if_pos (Or.inr h)]
  rw [if_neg h,if_neg h]
  exact ⟨hf.image _,(Set.ncard_image_of_injOn (from_inj t)).trans (by simpa [h] using hc)⟩

theorem companion_harmonic (ht : t.val = none) :
    companionFiber t = {-1,1/2,2} := by
  rw [companion_fiber,if_pos ht,harmonic ht,Set.image_pair]
  norm_num [fromSlope]

theorem companion_equi (ht : t.val = some 0) :
    companionFiber t = {w : ℂ | w^2-w+1 = 0} := by
  ext w
  rw [in_companion,equianharmonic ht]
  simp only [Set.mem_setOf_eq]
  by_cases h : w = -1
  · subst w; norm_num [toSlope]
  have hn : 1+w ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left h
  rw [toSlope,if_neg h]
  field_simp
  constructor
  · intro e
    exact (mul_eq_zero.mp (show (1+w)*(w^2-w+1) = 0 by linear_combination e/4)).resolve_left hn
  intro e; linear_combination 4*(1+w)*e

end FiniteHilbert.Segre.Four.Chart
