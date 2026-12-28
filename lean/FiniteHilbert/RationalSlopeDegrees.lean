import FiniteHilbert.IntegralSlopeDegree
import FiniteHilbert.SlopeFieldCriterion

/-! Classify nonempty and infinite strata by the splitting degree over the prime field. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}
variable {A B : Vec 3}

def degreeClasses (k : Subfield ℂ) (n : ℕ) :=
  generic '' {t : Parameter | t.val.getD 0 ∈ k ∧ degree k t = n}

theorem degree_infinite {n : ℕ} (h : (degreeClasses k n).Nonempty) :
    (degreeClasses k n).Infinite := by
  obtain ⟨_,t,⟨ht,rfl⟩,rfl⟩ := h
  refine Set.Infinite.mono ?_ (classes_iff.mpr (slope_triple ht))
  rintro _ ⟨s,⟨hs,he⟩,rfl⟩
  exact ⟨s,⟨hs,by rw [degree,degree,he]⟩,rfl⟩

theorem degree_witness {n : ℕ} (h : t.val.getD 0 ∈ k) (hd : degree k t = n) :
    (degreeClasses k n).Nonempty :=
  ⟨_,t,⟨h,hd⟩,rfl⟩

theorem rational_degrees (n : ℕ) :
    (degreeClasses ⊥ n).Nonempty ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by
  constructor
  · rintro ⟨_,t,⟨h,rfl⟩,rfl⟩
    have hv := degree_six h
    have hl := Nat.le_of_dvd (by decide : 0 < 6) hv
    generalize degree ⊥ t = m at *
    interval_cases m <;> norm_num at *
  rintro (rfl|rfl|rfl|rfl)
  · let t : Parameter := ⟨none,by simp⟩
    exact degree_witness (t := t) (Subfield.zero_mem _) (harmonic_degree _ rfl)
  · exact degree_witness (t := integralLabel 0) (prime_mem 0) (by simp [integral_degree])
  · have hs : DeltaSquare (-7) := ⟨1,by norm_num⟩
    exact degree_witness (t := integralLabel (-7)) (prime_mem _) (by norm_num [integral_degree,hs])
  exact degree_witness (t := integralLabel 1) (prime_mem _) (positive_six (by decide))

theorem rational_infinite (n : ℕ) :
    (degreeClasses ⊥ n).Infinite ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 :=
  (show (degreeClasses ⊥ n).Infinite ↔ (degreeClasses ⊥ n).Nonempty from
    ⟨Set.Infinite.nonempty,degree_infinite⟩).trans (rational_degrees n)

end FiniteHilbert.Segre.Four.Chart
