import FiniteHilbert.TerminalArithmeticCases

/-!
# Coefficient savings on cubic forms

Two moving pairs save n²-n+2 coefficients. Three pairs save
at least n² as soon as there is room for all six vectors.
-/
open HilbertModality
namespace FiniteHilbert.Terminal.Cubic

variable {n h : ℕ}

theorem step_count (n : ℕ) :
    monomialCount (n+1) 3 = monomialCount n 3 + monomialCount (n+1) 2 := by
  unfold monomialCount
  rw [show n+1+3-1 = (n+2).succ by omega,
    show n+3-1 = n+2 by omega,add_comm (Nat.choose _ _)]
  exact Nat.choose_succ_succ (n+2) 2

theorem two_steps (hn : 2 ≤ n) :
    monomialCount n 3 = monomialCount (n-2) 3 + n^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 2, Nat.add_sub_cancel,step_count (m+1),step_count m]
  nlinarith only [Rows.quad_twice (m+2),Rows.quad_twice (m+1)]

theorem three_saving (hn : 6 ≤ n) :
    monomialCount (n-3) 3 + 8 + 3*(n-6) + n^2 ≤ monomialCount n 3 := by
  rw [two_steps (n := n) (by omega),show n-2 = n-3+1 by omega,step_count (n-3)]
  have he : 8 + 3*(n-6) ≤ monomialCount (n-3+1) 2 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 6+m-3+1 = m+4 by omega,show 6+m-6 = m by omega]
    nlinarith only [Rows.quad_twice (m+4),Nat.zero_le (m^2),Nat.zero_le m]
  omega

theorem one_saving (hn : 4 ≤ n) (hh : n ≤ h+1) :
    n^2 + 1 ≤ h^2 + monomialCount n 2 := by
  have hl : 2*n ≤ monomialCount n 2 := by
    nlinarith only [Rows.quad_twice n,Nat.mul_le_mul_right n (show 3 ≤ n by omega)]
  nlinarith only [hl,Nat.pow_le_pow_left (show n-1 ≤ h by omega) 2,
    show n-1+1 = n by omega,congrArg (fun x : ℕ ↦ x^2) (show n-1+1 = n by omega)]

theorem two_saving (hn : 4 ≤ n) (hh : 2 ≤ h) (hr : n < 6 ∨ n ≤ h+2) :
    n^2 + 1 + (monomialCount (n-2) 3 + 2 + (n-4)) ≤ h^2 + monomialCount n 3 := by
  rw [two_steps (n := n) (by omega)]
  have h₁ : 4 ≤ h^2 := Nat.pow_le_pow_left hh 2
  have h₂ : h+1 ≤ h^2 := by nlinarith
  omega

end FiniteHilbert.Terminal.Cubic
