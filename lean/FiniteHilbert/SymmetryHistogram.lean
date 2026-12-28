import FiniteHilbert.SymmetrySums

/-!
# Nonrigid, doubly symmetric and eightfold symmetric orders
-/

noncomputable section
open HilbertModality FiniteHilbert.Inverse
namespace FiniteHilbert.Symmetry

variable {l : ℕ} {H K : HF}

/-- Hilbert functions of given length and order automorphism count. -/
def histogram (l n : ℕ) :=
  ((Length.functions l).filter fun H ↦ Nat.card (Classes H ≃o Classes H) = n).card

theorem histogram_eq (l n : ℕ) :
    histogram l n = ∑ p ∈ keys l, mult l p * (if 2 ^ bits p = n then 1 else 0) := by
  rw [histogram, Finset.card_filter,← sum_by_key l (fun p ↦ if 2 ^ bits p = n then 1 else 0)]
  exact Finset.sum_congr rfl fun H h ↦ by rw [at_key h]

theorem twice (l : ℕ) : histogram l 2 = correction l 2 := by
  rw [histogram_eq]
  have h := weighted l id (fun j ↦ if 2^j = 2 then 1 else 0) rfl rfl
  simp only [id, show ((2:ℕ)^1 = 2) from rfl,if_true,
    if_neg (show (2:ℕ)^3 ≠ 2 by decide),mul_one,mul_zero,add_zero] at h
  rw [h, correction,small]
  split_ifs <;> omega

theorem eightfold (l : ℕ) :
    histogram l 8 = if 12 ≤ l then 1 else 0 := by
  rw [histogram_eq]
  have h := weighted l id (fun j ↦ if 2^j = 8 then 1 else 0) rfl rfl
  simpa using h

theorem nonrigid (hl : 13 ≤ l) :
    histogram l 2 = 3 ∧ histogram l 8 = 1 := by
  rw [twice,eightfold,stable hl,if_pos (show 12 ≤ l by omega)]
  exact ⟨rfl,rfl⟩

theorem partition (l : ℕ) :
    histogram l 1 + histogram l 2 + histogram l 8 = Length.num l := by
  simp only [histogram,Finset.card_filter,← Finset.sum_add_distrib]
  have h (H : HF) (hh : H ∈ Length.functions l) :
      (if Nat.card (Classes H ≃o Classes H) = 1 then 1 else 0) +
      (if Nat.card (Classes H ≃o Classes H) = 2 then 1 else 0) +
      (if Nat.card (Classes H ≃o Classes H) = 8 then 1 else 0) = 1 := by
    obtain ⟨r⟩ := (classification_theorem H).1.mp (Length.mem_functions.mp hh).1
    rcases possible_sizes r with he | he | he <;> rw [he] <;> decide
  rw [Finset.sum_congr rfl h,Finset.sum_const,smul_eq_mul,mul_one]
  rfl

theorem rigid_count (l : ℕ) :
    histogram l 1 = Length.num l - (correction l 2 + if 12 ≤ l then 1 else 0) := by
  rw [← twice,← eightfold, ← partition l]
  omega

theorem stable_histogram (hl : 13 ≤ l) :
    histogram l 1 + 4 = Length.num l ∧ histogram l 2 = 3 ∧ histogram l 8 = 1 := by
  refine ⟨?_,nonrigid hl⟩
  have h := partition l
  rw [(nonrigid hl).1,(nonrigid hl).2] at h
  omega

end FiniteHilbert.Symmetry
