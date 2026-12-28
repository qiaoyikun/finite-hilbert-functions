import FiniteHilbert.TerminalArithmeticCases

/-!
# The cost of an invariant plane compared with an arbitrary plane

Split the two complementary dimensions into x+y and a+b. If the
rank and nullity of the operator are both at least k, the missing
cross terms total at least k(x+y) - floor(k²/2).
-/
namespace FiniteHilbert.Terminal.Flow

variable {x y a b k : ℕ}

theorem ordered_loss (hs : x+y ≤ a+b) (h : x ≤ y) (hk : k ≤ x+a) :
    k * (x+y) ≤ x*b + y*a + k^2/2 := by
  have hb : x*(x+y) + (y-x)*a ≤ x*b + y*a := by
    rw [Nat.sub_mul]
    have h1 := Nat.mul_le_mul_left x hs
    have h2 := Nat.mul_le_mul_right a h
    rw [mul_add x a] at h1
    omega
  rcases le_total k x with he|he
  · exact (Nat.mul_le_mul_right _ he).trans
      ((Nat.le_add_right _ _).trans (hb.trans (Nat.le_add_right _ _)))
  have hr : k - x ≤ a := by omega
  have hc := Nat.mul_le_mul_left (y-x) hr
  have ht : 2 * (k * (x+y)) ≤ 2 * (x*(x+y) + (y-x)*(k-x)) + k^2 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    nlinarith only [sq_nonneg ((x : ℤ) - v)]
  omega

theorem split_loss (hs : x+y ≤ a+b) (hk : k ≤ x+a) (hl : k ≤ y+b) :
    k * (x+y) ≤ x*b + y*a + k^2/2 := by
  rcases le_total x y with h|h
  · exact ordered_loss hs h hk
  rw [add_comm] at hs
  rw [add_comm a b] at hs
  rw [add_comm x y,add_comm (x*b)]
  exact ordered_loss hs h hl

theorem image_loss {r q R L z : ℕ} (hs : r ≤ q)
    (hd : R + L = r + q) (hw : x+y = r) (hx : x ≤ R) (hy : y ≤ L)
    (hr : k ≤ R) (hl : k ≤ L) (hz : z ≤ x * (R-x) + y * (L-y)) :
    z + k*r ≤ r*q + k^2/2 := by
  have he : (R-x) + (L-y) = q := by omega
  have hm := split_loss (x := x) (y := y) (a := R-x) (b := L-y) (k := k)
    (by omega) (by omega) (by omega)
  have hp : r*q = x*(R-x) + y*(L-y) + (x*(L-y) + y*(R-x)) := by
    rw [← hw,← he]
    ring
  rw [hw] at hm
  omega

end FiniteHilbert.Terminal.Flow
