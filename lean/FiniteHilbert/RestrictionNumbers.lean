import FiniteHilbert.TerminalArithmeticCases

/-!
# Numerical ranges for restriction

For d ≥ n the smaller terminal dimension is strictly below the
dimension one degree earlier. For d ≥ 4 that earlier dimension is at
least n². Cubics admit a separate estimate with two equations.
-/
open HilbertModality
namespace FiniteHilbert.Terminal.Flow

variable {n d q r m R k : ℕ}

theorem consecutive (hn : 0 < n) (hd : 0 < d) :
    monomialCount n d * d = (n+d-1) * monomialCount n (d-1) := by
  have he := Nat.succ_mul_choose_eq (n+(d-1)-1) (d-1)
  rw [show (n+(d-1)-1).succ = n+d-1 by omega,show (d-1).succ = d by omega] at he
  exact he.symm

theorem smaller_lt (hn : 0 < n) (hd : n ≤ d) (hs : q+r = monomialCount n d) :
    min r q < monomialCount n (d-1) := by
  have hp : 0 < monomialCount n (d-1) := Nat.choose_pos (by omega)
  have ht : monomialCount n d < 2 * monomialCount n (d-1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [consecutive hn (by omega),mul_right_comm 2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp
  omega

theorem previous_large (hn : 2 ≤ n) (hd : 4 ≤ d) :
    n^2 ≤ monomialCount n (d-1) := by
  rcases hn.eq_or_lt with he|he
  · rw [← he,Rows.binary_monomials]
    omega
  rw [sq]
  exact (Rows.higher_count he (by omega)).le

theorem previous_strict (hn : 3 ≤ n) (hd : 4 ≤ d) :
    n^2 < monomialCount n (d-1) := by
  rw [sq]
  exact Rows.higher_count hn (by omega)

theorem inner_product (hm : k ≤ m) (hr : m+k ≤ R) :
    k * R + m^2 ≤ m * R + k^2 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  nlinarith only [Nat.mul_le_mul_right s hm]

theorem cubic_cut (hm : 2 ≤ m) (hr : m+2 ≤ monomialCount n 2) :
    n^2 + m^2 + n ≤ m * monomialCount n 2 + 4 := by
  have hq := Rows.quad_twice n
  have := inner_product hm hr
  rw [mul_comm _ 2,mul_add,mul_one,← sq] at hq
  omega

end FiniteHilbert.Terminal.Flow
