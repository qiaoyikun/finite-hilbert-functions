import FiniteHilbert.RepeatedSlopes

/-! The whole affine family, including coincidences and laws outside the image. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
open SymSq

theorem family_orbit (x y : ℂ) :
    family x ∈ lawOrbit (family y) ↔ label x = label y := by
  by_cases hy : Good y
  · obtain ⟨t,_,ht⟩ := chart_value hy
    have h : family y ∈ orbit (generic t) := family_iff.mpr ht
    rw [show lawOrbit (family y) = orbit (generic t) from lawOrbit_eq h,
      family_iff,ht]
    rfl
  rw [show lawOrbit (family y) = orbit (discrete 3) from lawOrbit_eq (bad_class hy),
    bad_iff,(special_iff y).mpr hy,special_iff]

theorem repeated_fiber : {x | family x ∈ orbit (discrete 3)} = ({0,1,2} : Set ℂ) := by
  ext x
  simp only [Set.mem_setOf_eq,bad_iff,Good,not_and_or,not_not,Set.mem_insert_iff,
    Set.mem_singleton_iff]

def possible (s : Set ℂ) :=
  s.Finite ∧ (s.ncard = 0 ∨ s.ncard = 2 ∨ s.ncard = 3 ∨ s.ncard = 6)

theorem affine_count (β : Law 6) : possible {x | family x ∈ lawOrbit β} := by
  by_cases h : ∃ y, family y ∈ lawOrbit β
  · obtain ⟨y,hy⟩ := h
    rw [← lawOrbit_eq hy]
    by_cases hg : Good y
    · obtain ⟨t,_,ht⟩ := chart_value hg
      rw [show lawOrbit (family y) = orbit (generic t) from lawOrbit_eq (family_iff.mpr ht)]
      obtain ⟨hf,hc⟩ := family_count t
      exact ⟨hf,by rw [hc]; split <;> simp⟩
    rw [show lawOrbit (family y) = orbit (discrete 3) from lawOrbit_eq (bad_class hg),
      repeated_fiber]
    refine ⟨by simp,Or.inr (Or.inr (Or.inl ?_))⟩
    rw [Set.ncard_insert_of_notMem (by norm_num : (0:ℂ) ∉ ({1,2} : Set ℂ)),
      Set.ncard_pair (by norm_num)]
  rw [show {x | family x ∈ lawOrbit β} = ∅ from Set.not_nonempty_iff_eq_empty.mp h]
  simp [possible]

end FiniteHilbert.Segre.Four.Chart
