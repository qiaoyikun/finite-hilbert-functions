import FiniteHilbert.SplitSpectrum
import FiniteHilbert.SlopeEquation
import FiniteHilbert.QuaternaryRational

/-! Splitting is governed by a root, whereas a form only requires the invariant. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}
open Parameters Descent

theorem split_harmonic (k : Subfield ℂ) (h : t.val = none) : Split k t := by
  rw [split_iff,harmonic h]
  refine ⟨2/3,Set.mem_insert _ _,k.div_mem ?_ ?_⟩
  · simpa using natCast_mem k 2
  simpa using natCast_mem k 3

theorem split_equation (h : t.val = some y) :
    Split k t ↔ ∃ z ∈ k, equation y z = 0 := by
  rw [split_iff]
  constructor
  · rintro ⟨x,hx,hk⟩
    refine ⟨x-1,k.sub_mem hk k.one_mem,(finite_label _ _).mp ?_⟩
    rw [sub_add_cancel,← h]
    exact hx
  rintro ⟨z,hz,he⟩
  exact ⟨z+1,((finite_label _ _).mpr he).trans h.symm,k.add_mem hz k.one_mem⟩

theorem split_parameter (h : Split k t) : t.val.getD 0 ∈ k := by
  obtain ⟨x,hx,hk⟩ := split_iff.mp h
  rw [← show label x = t.val from hx,label_formula]
  split
  · exact k.zero_mem
  have hz := k.pow_mem (k.sub_mem hk k.one_mem) 2
  refine k.div_mem (k.mul_mem (k.neg_mem ?_) (k.pow_mem (k.add_mem k.one_mem
    (k.mul_mem ?_ hz)) 3)) (k.mul_mem ?_ (k.pow_mem (k.sub_mem k.one_mem (k.mul_mem ?_ hz)) 2))
  · simpa using natCast_mem k 27
  · simpa using natCast_mem k 3
  · simpa using natCast_mem k 64
  simpa using natCast_mem k 9

theorem Split.form (h : Split k t) : HasForm k (generic t) :=
  (moving_form k t).mpr (split_parameter h)

end FiniteHilbert.Segre.Four.Chart
