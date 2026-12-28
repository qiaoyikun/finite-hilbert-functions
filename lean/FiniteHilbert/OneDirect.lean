import HilbertModality.CountOne

/-!
# A direct calculation of the modality-one count

This reduction starts at the companion's row sum g_eq. It uses neither
the table of twelve initial values nor the recurrence. Two floor terms
combine with the single ray of period four.
-/

open HilbertModality.Counts
namespace FiniteHilbert.CountReduction

variable {l : ℕ}

theorem ray_tail (hl : 31 ≤ l) (a d : ℕ) (ha : a ≤ 30) :
    ray a d l = bit (l % d = a % d) := by
  have h : a ≤ l := by omega
  have e : (l-a)%d = 0 ↔ l%d = a%d :=
    Nat.dvd_iff_mod_eq_zero.symm.trans ((Nat.modEq_iff_dvd' h).symm.trans Nat.ModEq.comm)
  simp only [ray,bit,h,true_and,e]

theorem stair_tail (hl : 31 ≤ l) (a : ℕ) (ha : a ≤ 30) :
    stair a l = (l-a)/4+1 := if_pos (by omega)

/-- After grouping all arithmetic progressions, only one floor with a
period-four correction and a pair of equal floors remain. -/
theorem grouped (hl : 31 ≤ l) :
    g l = 2*((l-1)/4) + l/4 + 5 + l%2 + bit (l%4 = 3) +
      bit (l%3 = 0) + bit (l%6 = 0) := by
  rw [g_eq]
  simp (disch := decide) only [numOne,numA,numB,numC,numD,numE,numF,numG,
    point_large hl,except_large hl,ray_tail hl,stair_tail hl]
  simp only [Nat.mod_one,Nat.reduceMod]
  have he : bit (l%2 = 0) = 1 - l%2 := by unfold bit; split <;> omega
  have ho : bit (l%2 = 1) = l%2 := by unfold bit; split <;> omega
  simp only [he,ho,show bit True = 1 by decide]
  omega

theorem direct (hl : 31 ≤ l) :
    g l + (l+1)/4 = l + 3 + 2*(l%2) + bit (3 ∣ l) + bit (6 ∣ l) := by
  rw [grouped hl]
  simp only [bit,Nat.dvd_iff_mod_eq_zero]
  have h : (l-1)/4 + (l+1)/4 = (l-1)/2 := by omega
  split_ifs <;> omega

theorem correction_direct (hl : 31 ≤ l) :
    correction l = 11 + ((l+1)%4 : ℕ) + 8*(l%2 : ℕ) +
      4*(bit (3 ∣ l) : ℤ) + 4*bit (6 ∣ l) := by
  have := direct hl
  unfold correction
  omega

theorem marker (hl : 31 ≤ l) : correction l = 20 ↔ 12 ∣ l := by
  rw [correction_direct hl]
  simp only [bit, Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> omega

theorem shift (hl : 31 ≤ l) : g (l+12) = g l + 9 := by
  have h := direct hl
  have h' := direct (show 31 ≤ l+12 by omega)
  rw [show (l+12)%2=l%2 by omega,
    show bit (3 ∣ l+12) = bit (3 ∣ l) by unfold bit; split_ifs <;> omega,
    show bit (6 ∣ l+12) = bit (6 ∣ l) by unfold bit; split_ifs <;> omega] at h'
  omega

/-- One value occurring exactly at multiples of d detects every eventual period. -/
theorem period_iff {α : Type*} (F : ℕ → α) (a : α) {d m : ℕ} (hd : 1 ≤ d)
    (hs : ∀ l ≥ m, F (l+d) = F l) (ha : ∀ l ≥ m, F l = a ↔ d ∣ l) (t : ℕ) :
    (∃ N, ∀ l ≥ N, F (l+t) = F l) ↔ d ∣ t := by
  constructor
  · rintro ⟨N,h⟩
    let k := d*(N+m)
    have hk : N+m ≤ k := (one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hd)
    have h₀ : d ∣ k := Nat.dvd_mul_right _ _
    exact (Nat.dvd_add_iff_right h₀).mpr ((ha (k+t) (by omega)).mp
      ((h k (by omega)).trans ((ha k (by omega)).mpr h₀)))
  rintro ⟨j,rfl⟩
  refine ⟨m, fun l hl ↦ ?_⟩
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, ← add_assoc, hs _ (by omega), ih]

theorem period (t : ℕ) :
    (∃ N, ∀ l ≥ N, correction (l+t) = correction l) ↔ 12 ∣ t := by
  apply period_iff correction 20 (m := 31) (by decide) _ (fun _ h ↦ marker h)
  intro l hl
  rw [correction,correction,shift hl]
  omega

end FiniteHilbert.CountReduction
