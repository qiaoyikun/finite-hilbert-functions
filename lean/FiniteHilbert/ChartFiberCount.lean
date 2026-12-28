import FiniteHilbert.ChartPairs
import FiniteHilbert.CenteredParameter
import FiniteHilbert.NormalizedClass

/-! The two exceptional fibers and the six-element general fiber for the diagonal family. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
open TerminalQuartic

theorem zero_iff (x : ℂ) : label (x+1) = some 0 ↔ p x = 0 := by
  rw [label_formula,add_sub_cancel_right]
  by_cases h : q x = 0
  · rw [if_pos h]
    have hp : p x ≠ 0 := by
      intro e
      unfold p at e
      unfold q at h
      apply one_ne_zero (α := ℂ)
      linear_combination (3*e+h)/4
    simp [hp]
  simp [h]

theorem centered_fiber (h : label (x+1) = t.val) :
    fiber t = (fun y ↦ y+1) '' mates x := by
  ext a
  change label a = t.val ↔ _
  rw [← h]
  constructor
  · intro he
    exact ⟨a-1,(label_eq x (a-1)).mp (by rw [sub_add_cancel,he]),sub_add_cancel a 1⟩
  rintro ⟨b,hb,rfl⟩
  exact ((label_eq x b).mpr hb).symm

theorem fiber_count (t : Parameter) :
    (fiber t).Finite ∧ (fiber t).ncard = if t.val = some 0 ∨ t.val = none then 2 else 6 := by
  obtain ⟨l,hl,he⟩ := generic_normal t
  let x := l-1
  have hx : x+1 = l := sub_add_cancel _ _
  have ht : label (x+1) = t.val := by rw [hx]; exact (generic_iff hl t).mp he
  have hg : Good (x+1) := hx.symm ▸ hl
  obtain ⟨hf,hc⟩ := mates_count hg
  rw [centered_fiber ht,← ht]
  simp only [zero_iff,pole_iff]
  exact ⟨hf.image _,(Set.ncard_image_of_injective _
    (fun _ _ h ↦ add_right_cancel h)).trans hc⟩

theorem harmonic (h : t.val = none) : fiber t = {2/3,4/3} := by
  ext a
  change label a = t.val ↔ _
  rw [h,← sub_add_cancel a 1,pole_iff,sub_add_cancel]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rw [show q (a-1) = -9*((a-2/3)*(a-4/3)) by unfold q; ring]
  norm_num [mul_eq_zero,sub_eq_zero]

theorem equianharmonic (h : t.val = some 0) :
    fiber t = {a | 3*a^2-6*a+4 = 0} := by
  ext a
  change label a = t.val ↔ 3*a^2-6*a+4 = 0
  have he : label a = some 0 ↔ p (a-1) = 0 := by simpa using zero_iff (a-1)
  rw [h,he,show p (a-1) = 3*a^2-6*a+4 by unfold p; ring]

end FiniteHilbert.Segre.Four.Chart
