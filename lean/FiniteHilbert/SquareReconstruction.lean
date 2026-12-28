import FiniteHilbert.SquaredCubic

/-! Recover a centred slope from the squares of two transforms in the ordinary fibre. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}
open Parameters Descent
open IntermediateField Module
variable {r z : ℂ} {σ : ℂ ≃+* ℂ} {E : IntermediateField k ℂ}

theorem transform_square (h : z+1 ∈ fiber t) (hq : q z ≠ 0) : left z ^ 2 ∈ squared t := by
  rw [squared_eq (show label (z+1) = t.val from h),mates_three hq]
  exact ⟨left z,.inl (.inr (show left z ∈ pair (left z) from rfl)),rfl⟩

theorem transform_identity (hq : q z ≠ 0) (hp : p z ≠ 0) :
    ((9*z^2+1)*left z^2-z^2-1)/(6*left z^2+2) = z := by
  have h₁ := (denoms hq).1
  have he : left z ^ 2 * (3*z-1)^2 = (z+1)^2 := by
    rw [← mul_pow,left,div_mul_cancel₀ _ h₁]
  have hn : 6*left z ^ 2+2 ≠ 0 := by
    intro hh
    apply hp
    unfold p
    linear_combination ((3*z-1)^2*hh-6*he)/8
  rw [div_eq_iff hn]
  linear_combination he

theorem squared_recover (ht : t.val = some r) (hr : r ≠ 0) (hx : x ∈ fiber t)
    (hs : squared t ⊆ (k : Set ℂ)) : x ∈ k := by
  let a := x-1
  have ha : a+1 ∈ fiber t := by simpa [a] using hx
  have hl : label (a+1) = some r := (show label (a+1) = t.val from ha).trans ht
  have hq : q a ≠ 0 := equation_denominator ((finite_label _ _).mp hl)
  have hp : p a ≠ 0 := fun h ↦ hr (Option.some.inj (hl.symm.trans ((zero_iff _).mpr h)))
  have hu : a^2 ∈ k := hs ⟨x,hx,rfl⟩
  have hv := hs (transform_square ha hq)
  have hz : a ∈ k := by
    rw [← transform_identity hq hp]
    refine k.div_mem (k.sub_mem (k.sub_mem (k.mul_mem (k.add_mem
      (k.mul_mem ?_ hu) k.one_mem) hv) hu) k.one_mem) (k.add_mem (k.mul_mem ?_ hv) ?_)
    · simpa using natCast_mem k 9
    · simpa using natCast_mem k 6
    simpa using natCast_mem k 2
  simpa [a] using k.add_mem hz k.one_mem

end FiniteHilbert.Segre.Four.Chart
