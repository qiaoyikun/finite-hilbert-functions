import HilbertModality.LargeEmbedding
import HilbertModality.AxisCount

/-!
# Small products of complementary dimensions

Use the smaller of the two last entries. The inequality
k(q+r) ≤ qr + k² for k ≤ q,r avoids enumeration of large ranges.
-/

open HilbertModality
namespace FiniteHilbert.Terminal

variable {n d q r : ℕ}

theorem product_bound {k : ℕ} (hl : k ≤ q) (hr : k ≤ r) :
    k * (q+r) ≤ q*r + k^2 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hr
  nlinarith only [Nat.zero_le (a*b)]

theorem two_letters (hn : 0 < n) (hq : 0 < q) (hr : 0 < r)
    (hs : q+r = monomialCount n d) : 2 ≤ n := by
  by_contra! h
  obtain rfl : n = 1 := by omega
  simp [monomialCount] at hs
  omega

theorem small_quadratic (hn : 2 ≤ n) (hq : 0 < q) (ho : q ≤ r)
    (hs : q+r = monomialCount n 2) (hp : q*r ≤ n^2) :
    q = 1 ∨ (n = 3 ∧ q = 2 ∧ r = 4) ∨ (n = 3 ∧ q = 3 ∧ r = 3) ∨
    (n = 4 ∧ q = 2 ∧ r = 8) := by
  by_cases h : q = 1
  · exact Or.inl h
  have hl : 2 ≤ q := by omega
  have ht := product_bound hl (hl.trans ho)
  rw [hs,mul_comm,Rows.quad_twice,mul_add,mul_one,← sq] at ht
  have hu : 3 ≤ q → 3 * (q+r) ≤ q*r + 9 := fun he ↦ product_bound he (he.trans ho)
  rcases show n = 2 ∨ n = 3 ∨ n = 4 by omega with rfl|rfl|rfl
  · change q+r = 3 at hs
    omega
  · change q+r = 6 at hs
    omega
  change q+r = 10 at hs
  omega

theorem small_higher (hn : 2 ≤ n) (hd : 3 ≤ d) (hq : 0 < q) (ho : q ≤ r)
    (hs : q+r = monomialCount n d) (hp : q*r ≤ n^2) :
    (n = 2 ∧ d = 3 ∧ q = 1 ∧ r = 3) ∨ (n = 2 ∧ d = 3 ∧ q = 2 ∧ r = 2) ∨
    (n = 2 ∧ d = 4 ∧ q = 1 ∧ r = 4) ∨ (n = 3 ∧ d = 3 ∧ q = 1 ∧ r = 9) := by
  have hu := product_bound (show 1 ≤ q from hq) (hq.trans_le ho)
  have ht : 2 ≤ q → 2 * (q+r) ≤ q*r + 4 := fun he ↦ product_bound he (he.trans ho)
  rcases show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega with rfl|rfl|ha
  · rw [Rows.binary_monomials] at hs
    omega
  · have hd' : d = 3 := by
      have hm := strictMono_nat_of_lt_succ (Rows.monomial_step (by decide : 2 ≤ 3))
      by_contra! he
      have hh : 15 ≤ monomialCount 3 d := hm.monotone (by omega : 4 ≤ d)
      omega
    subst d
    change q+r = 10 at hs
    omega
  have hh := LargeEmbedding.large_last ha hd
  rw [← sq] at hh
  omega

end FiniteHilbert.Terminal
