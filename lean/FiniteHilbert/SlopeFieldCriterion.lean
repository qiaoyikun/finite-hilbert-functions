import FiniteHilbert.ThreeSquarePoints
import FiniteHilbert.SlopeSplittingFields
import FiniteHilbert.SlopeCubicDegree

/-! The least fields that occur, with an infinite fibre theorem for each of them. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}
variable {A B : Vec 3}

def TripleField (E : IntermediateField k ℂ) : Prop :=
  ∃ S, StableScalars k S ∧ S.ncard = 3 ∧ adjoin k S = E

theorem slope_triple (h : t.val.getD 0 ∈ k) : TripleField (slopeField k t) := by
  by_cases he : t.val = some 0 ∨ t.val = none
  · obtain ⟨x,hx⟩ := fiber_nonempty t
    have h₀ : x-1 ≠ 0 := sub_ne_zero.mpr (mem_fiber.mp hx).choose.2.1
    have hs := square_mem_of_one h (by rw [squared_count,if_pos he]) hx
    exact ⟨_,opposite_stable hs,opposite_card h₀,(opposite_field k _).trans (centered_adjoin k hx)⟩
  obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp (fun hn ↦ he (.inr hn))
  exact ⟨_,squared_stable h,by rw [squared_count,if_neg he],
    adjoin_squares hr (fun e ↦ he (.inl (by rw [hr,e]))) k⟩

theorem triple_iff : (parametersFor E).Nonempty ↔ TripleField E := by
  constructor
  · rintro ⟨t,h,rfl⟩
    exact slope_triple h
  rintro ⟨S,hs,hc,rfl⟩
  exact (infinite_parameters hs hc).nonempty

theorem classes_iff : (classesFor E).Infinite ↔ TripleField E := by
  constructor
  · intro hi
    exact triple_iff.mp (Set.image_nonempty.mp hi.nonempty)
  rintro ⟨S,hs,hc,rfl⟩
  exact infinite_classes hs hc

theorem occurs_iff_infinite : (classesFor E).Nonempty ↔ (classesFor E).Infinite := by
  rw [classesFor,Set.image_nonempty,triple_iff]
  exact classes_iff.symm

end FiniteHilbert.Segre.Four.Chart
