import FiniteHilbert.SplitTwoTests
import FiniteHilbert.QuadraticScalarDegree

/-! The factor two in the splitting degree is detected by the quadratic test. -/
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

theorem square_generator (ht : t.val = some r) (hd : SquareDelta k r)
    (hz : z ∈ squared t) : adjoin k {z} = slopeField k t := by
  refine le_antisymm (adjoin_simple_le_iff.mpr (squared_subset k t hz)) ?_
  obtain ⟨x,hx,rfl⟩ := hz
  rw [← single_slope k hx,adjoin_simple_le_iff]
  let L := adjoin k {(x-1)^2}
  apply recover_mem (k := L.toSubfield) ht hx
  · exact base_mem L ((delta_iff ht (centered_in hx)).mp hd)
  exact mem_adjoin_simple_self k _

theorem parameter_mem (ht : t.val = some r) (hr : r ∈ k) : t.val.getD 0 ∈ k := by
  rw [ht]; exact hr

theorem degree_three (ht : t.val = some r) (hr : r ∈ k) (hd : SquareDelta k r) :
    degree k t ∣ 3 := by
  have h := (squared_stable (parameter_mem ht hr)).degree_dvd (squared_finite t)
    (fun _ hx ↦ square_generator ht hd hx)
  rw [squared_count] at h
  split at h
  · exact dvd_trans h (by decide)
  exact h

theorem degree_even (ht : t.val = some r) (hr : r ∈ k) (hd : ¬ SquareDelta k r) :
    2 ∣ degree k t := by
  obtain ⟨x,hx⟩ := fiber_nonempty t
  have he := centered_in hx
  refine twice_dvd ?_ (mt (delta_iff ht he).mpr hd) ?_
  · rw [radical_sq ht he]
    refine k.sub_mem (k.neg_mem ?_) (k.mul_mem ?_ hr)
    · simpa using natCast_mem k 27
    simpa using natCast_mem k 64
  let L := slopeField k t
  exact radical_mem (k := L.toSubfield) (L.sub_mem (slope_mem k hx) (one_mem _))

end FiniteHilbert.Segre.Four.Chart
