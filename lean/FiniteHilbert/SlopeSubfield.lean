import FiniteHilbert.ChartFiberCount

/-! One rational slope makes all normalized slopes rational over the same subfield. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}

theorem pair_subset (h : x ∈ k) : pair x ⊆ (k : Set ℂ) := by
  rw [pair_eq]
  exact Set.insert_subset h (Set.singleton_subset_iff.mpr (k.neg_mem h))

theorem mates_subset (h : x ∈ k) : mates x ⊆ (k : Set ℂ) := by
  by_cases hq : q x = 0
  · rw [mates_pair (.inr hq)]
    exact pair_subset h
  rw [mates_three hq]
  have h₃ := k.mul_mem (show (3 : ℂ) ∈ k from by simpa using natCast_mem k 3) h
  exact Set.union_subset (Set.union_subset (pair_subset h)
      (pair_subset (k.div_mem (k.add_mem h k.one_mem) (k.sub_mem h₃ k.one_mem))))
    (pair_subset (k.div_mem (k.sub_mem h k.one_mem) (k.add_mem h₃ k.one_mem)))

theorem fiber_subset (hx : x ∈ fiber t) (h : x ∈ k) : fiber t ⊆ (k : Set ℂ) := by
  have he : label (x - 1 + 1) = t.val := by rw [sub_add_cancel]; exact hx
  rw [centered_fiber he]
  rintro _ ⟨y,hy,rfl⟩
  exact k.add_mem (mates_subset (k.sub_mem h k.one_mem) hy) k.one_mem

end FiniteHilbert.Segre.Four.Chart
