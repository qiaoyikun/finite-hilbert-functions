import FiniteHilbert.SlopeDegree

/-! The one or three values of the squared centred slope. -/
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

def squared (t : Parameter) := (fun x ↦ (x-1)^2) '' fiber t

theorem squared_finite (t : Parameter) : (squared t).Finite := (fiber_count t).1.image _

theorem squared_stable (h : t.val.getD 0 ∈ k) : StableScalars k (squared t) := by
  rintro _ ⟨x,hx,rfl⟩ σ hσ
  exact ⟨σ x,fiber_stable h hx hσ,by simp⟩

theorem squared_subset (k : Subfield ℂ) (t : Parameter) :
    squared t ⊆ (slopeField k t : Set ℂ) := by
  rintro _ ⟨x,hx,rfl⟩
  exact (slopeField k t).pow_mem ((slopeField k t).sub_mem (slope_mem k hx) (one_mem _)) 2

theorem squared_eq (h : label (z+1) = t.val) :
    squared t = (fun y ↦ y^2) '' mates z := by
  rw [squared,centered_fiber h,Set.image_image]
  simp

theorem squared_pair (z : ℂ) : (fun y ↦ y^2) '' pair z = {z^2} := by
  rw [pair_eq,Set.image_pair,neg_sq,Set.insert_eq_of_mem (Set.mem_singleton _)]

theorem squared_count (t : Parameter) :
    (squared t).ncard = if t.val = some 0 ∨ t.val = none then 1 else 3 := by
  obtain ⟨x,hx⟩ := fiber_nonempty t
  obtain ⟨hg,_⟩ := mem_fiber.mp hx
  let a := x-1
  have ha : a+1 = x := sub_add_cancel _ _
  have he : label (a+1) = t.val := by rw [ha]; exact hx
  rw [squared_eq he,← he]
  simp only [zero_iff,pole_iff]
  split
  · rename_i h
    rw [mates_pair h,squared_pair,Set.ncard_singleton]
  rename_i h
  push_neg at h
  obtain ⟨h₁,h₂,h₃⟩ := separate (show Good (a+1) from ha.symm ▸ hg) h.1 h.2
  rw [mates_three h.2,Set.image_union,Set.image_union,squared_pair,squared_pair,squared_pair]
  rw [Set.union_assoc,Set.singleton_union,Set.singleton_union]
  rw [Set.ncard_insert_of_notMem (by simp [h₁,h₂]) (by simp),Set.ncard_pair h₃]

end FiniteHilbert.Segre.Four.Chart
