import FiniteHilbert.SharpTerminal

/-! The four possible sizes of a quadratic layer with a smallest possible orbit. -/

open HilbertModality
namespace FiniteHilbert.Monomial.Sharp
open Side Calculator

variable {n q : ℕ}

theorem fit_quadratic (s : Side) (hn : 2 ≤ n) (hq : q < (n+1).choose 2) :
    s.Fits [1,n,q] ↔ q = s.size n 2 0 ∨ q = s.size n 2 1 := by
  have he : terminal n 1 q = [1,n,q] := by simp [terminal,fullSequence]
  rw [← he,Terminal.fits s hn le_rfl hq]
  constructor
  · rintro ⟨c,hc,h⟩
    interval_cases c
    · exact .inl h.symm
    · exact .inr h.symm
  rintro (h|h)
  · exact ⟨0,by decide,h.symm⟩
  exact ⟨1,le_rfl,h.symm⟩

theorem first_quadratic (hn : 2 ≤ n) (hq : q < (n+1).choose 2) :
    first.Fits [1,n,q] ↔ q = (n+1).choose 2 - n ∨ q = (n+1).choose 2 - 1 := by
  rw [fit_quadratic first hn hq]
  simp [size,monomialCount]

theorem last_quadratic (hn : 2 ≤ n) (hq : q < (n+1).choose 2) :
    last.Fits [1,n,q] ↔ q = 1 ∨ q = n := by
  rw [fit_quadratic last hn hq]
  simp [size,monomialCount]

theorem quadratic_count (hn : 2 ≤ n) (hq : 0 < q) (hu : q < (n+1).choose 2) :
    sharpCount [1,n,q] =
      (if q = (n+1).choose 2 - n ∨ q = (n+1).choose 2 - 1 then 1 else 0) +
      (if 3 ≤ n ∧ (q = 1 ∨ q = n) then 1 else 0) := by
  have h₁ : 0 < n := by omega
  have hw : wellFormed [1,n,q] = true := by simp [wellFormed,h₁,hq]
  have hf : ¬([1,n,q] = [1] ∨ f1 [1,n,q] = true) := by
    rintro (h|h)
    · simp at h
    simp only [f1,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at h
    exact hu.ne (h.2 1 (by change 1 < 2; decide))
  have ha : first ∈ sides [1,n,q] ↔
      q = (n+1).choose 2 - n ∨ q = (n+1).choose 2 - 1 := by
    rw [mem_sides,first_quadratic hn hu,and_iff_right (.inl rfl)]
  have hb : last ∈ sides [1,n,q] ↔ 3 ≤ n ∧ (q = 1 ∨ q = n) := by
    rw [mem_sides,last_quadratic hn hu,or_iff_right (by decide : last ≠ first)]
    rfl
  rw [sharpCount,if_neg hf,if_pos ⟨hn,hw⟩,sides_card,if_congr ha rfl rfl,if_congr hb rfl rfl]

theorem quadratic_positive (hn : 2 ≤ n) (hq : 0 < q) (hu : q < (n+1).choose 2) :
    0 < sharpCount [1,n,q] ↔ q = 1 ∨ q = n ∨ q = (n+1).choose 2 - n ∨
      q = (n+1).choose 2 - 1 := by
  rw [quadratic_count hn hq hu]
  by_cases h : n = 2
  · subst n
    change q < 3 at hu
    interval_cases q <;> decide
  split_ifs <;> omega

theorem quadratic_two (hn : 2 ≤ n) (hq : 0 < q) (hu : q < (n+1).choose 2) :
    sharpCount [1,n,q] = 2 ↔ n = 3 ∧ q = 3 := by
  rw [quadratic_count hn hq hu]
  by_cases hl : 4 ≤ n
  · have h : 2*n < (n+1).choose 2 := by
      rw [Nat.choose_two_right,Nat.add_sub_cancel]
      have := Nat.mul_le_mul_right n hl
      rw [Nat.add_mul,Nat.one_mul]
      omega
    split_ifs <;> omega
  have hs : n = 2 ∨ n = 3 := by omega
  rcases hs with rfl|rfl
  · change q < 3 at hu
    interval_cases q <;> decide
  change q < 6 at hu
  interval_cases q <;> decide

end FiniteHilbert.Monomial.Sharp
