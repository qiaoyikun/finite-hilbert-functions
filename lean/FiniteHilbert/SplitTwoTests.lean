import FiniteHilbert.SlopeRadical
import FiniteHilbert.SquaredCubic

/-! Separate the sextic root criterion into a quadratic and a cubic test. -/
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

theorem centered_in (h : x ∈ fiber t) : x-1+1 ∈ fiber t := by rwa [sub_add_cancel]

theorem radical_mem (hz : z ∈ k) : radical z ∈ k := by
  have h₂ := k.pow_mem hz 2
  refine k.div_mem (k.mul_mem (k.mul_mem ?_ hz) (k.sub_mem h₂ k.one_mem))
    (k.sub_mem k.one_mem (k.mul_mem ?_ h₂))
  · simpa using natCast_mem k 27
  simpa using natCast_mem k 9

theorem recover_mem (ht : t.val = some r) (hx : x ∈ fiber t)
    (hd : radical (x-1) ∈ k) (hs : (x-1)^2 ∈ k) : x ∈ k := by
  have he := reconstruct ht (centered_in hx)
  have hz : x-1 ∈ k := by
    rw [← he]
    refine k.div_mem (k.mul_mem hd (k.sub_mem k.one_mem (k.mul_mem ?_ hs)))
      (k.mul_mem ?_ (k.sub_mem hs k.one_mem))
    · simpa using natCast_mem k 9
    simpa using natCast_mem k 27
  simpa using k.add_mem hz k.one_mem

theorem split_two (ht : t.val = some r) :
    Split k t ↔ SquareDelta k r ∧ HasCubicRoot k r := by
  rw [root_iff ht,split_iff]
  constructor
  · rintro ⟨x,hx,hk⟩
    exact ⟨(delta_iff ht (centered_in hx)).mpr (radical_mem (k.sub_mem hk k.one_mem)),
      _,⟨x,hx,rfl⟩,k.pow_mem (k.sub_mem hk k.one_mem) 2⟩
  rintro ⟨hd,_,⟨x,hx,rfl⟩,hs⟩
  exact ⟨x,hx,recover_mem ht hx ((delta_iff ht (centered_in hx)).mp hd) hs⟩

end FiniteHilbert.Segre.Four.Chart
