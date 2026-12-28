import FiniteHilbert.LengthTotals
import HilbertModality.CountCorollary

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length


/-- A check of the small example directly from the exact sums. -/
theorem totals_six : num 6 = 8 ∧ vertices 6 = 25 ∧ covers 6 = 20 := by
  rw [← Prod.mk.injEq,← totals_eq,exact_totals,num_eq,numFinite,remainder,small_ordered (by decide)]
  decide

theorem short_bound (l : ℕ) : (short l).1 ≤ 2*l+3 ∧ (short l).2 ≤ 3*l+3 := by
  unfold short
  dsimp only
  split_ifs <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> omega

theorem remainder_large {l : ℕ} (h : 31 ≤ l) :
    remainder l = (ordered l+2,0) +
      squareCount l • (column l,column l-1) + short l +
      (3,2) + (5,5) + (14,24) + (18,31) + num10 l • (3*l-8,6*l-23) + (10,13) := by
  have hp (n : ℕ) (hn : n < l) : point n l = 0 := if_neg (ne_of_gt hn)
  have hr (n : ℕ) (hn : n ≤ l) : ray n 1 l = 1 := if_pos ⟨hn,Nat.mod_one _⟩
  have ht : trivialCount l = 2 := by
    unfold trivialCount bit
    rw [if_pos (by omega),if_pos (by omega)]
  simp [remainder,remainingRows,hp 1 (by omega),hp 10 (by omega),hp 9 (by omega),hp 12 (by omega),
    hp 15 (by omega),hp 8 (by omega),hp 16 (by omega),hr 7 (by omega),hr 12 (by omega),
    hr 6 (by omega),ht,weight7,weight9,show l ≠ 10 by omega,show l ≠ 6 by omega]

theorem remainder_bound {l : ℕ} (hl : 31 ≤ l) :
    (remainder l).1 ≤ 20*l ∧ (remainder l).2 ≤ 20*l := by
  have ho := (ordered_log l).trans (Nat.mul_le_mul_left 2 (Nat.log_le_self 2 l))
  have hc : column l ≤ 4*l+3 := by
    unfold column
    have := Nat.sqrt_le_self (8*l+9)
    omega
  have h₁ : squareCount l ≤ 1 := bit_le _
  have h₂ : num10 l ≤ 1 := bit_le _
  have h₃ := short_bound l
  have hm {n : ℕ} (hn : n ≤ 1) (a : ℕ) : n*a ≤ a := by simpa using Nat.mul_le_mul_right a hn
  rw [remainder_large hl]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  simp only [nsmul_eq_mul,Nat.cast_id]
  have := hm h₁ (column l)
  have := hm h₁ (column l-1)
  have := hm h₂ (3*l-8)
  have := hm h₂ (6*l-23)
  omega

end FiniteHilbert.Length
