import FiniteHilbert.SegreJordan

/-! Allow a new block of length one to arise from length zero. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}

def singleBlock (a : K) (m : ℕ) : Blocks K :=
  if m = 0 then [] else [(a,m)]

theorem single_pos (a : K) (hm : 0 < m) : singleBlock a m = [(a,m)] :=
  if_neg hm.ne'

@[simp] theorem single_valid (a : K) (m : ℕ) : valid (singleBlock a m) := by
  cases m <;> simp [singleBlock]

@[simp] theorem single_size (a : K) (m : ℕ) : size (singleBlock a m) = m := by
  cases m <;> simp [singleBlock]

theorem single_profile (a t : K) (m j : ℕ) :
    profile (singleBlock a m) t j = if a = t then min j m else 0 := by
  cases m <;> simp [singleBlock]

theorem single_record [Field K] (a : K) (m : ℕ) : Records (jordan a m) (singleBlock a m) := by
  by_cases hm : 0 < m
  · rw [single_pos _ hm]
    exact jordan_record _ hm
  obtain rfl : m = 0 := by omega
  exact ⟨valid_nil,by simp,fun _ _ ↦ (finrank_zero_iff.mpr inferInstance).symm⟩

end FiniteHilbert.Segre.Deformation
