import FiniteHilbert.TriangleCount

/-!
# Adding the costs of the successive matrix and form restrictions

The self step flips the sign. A pair of nonzero opposite eigenvalues
has a joint scalar cost of at most one.
-/
namespace FiniteHilbert.Terminal.Quadrics

def weight (s : Bool) (n z : ℕ) := if s then n+z else n-z

def Budget (s : Bool) (n z k u : ℕ) : Prop :=
  2*(k + 2*u) + weight s n z ≤ 2*(n^2+n)

variable {n m p h l z k u k' u' : ℕ}

theorem self_add (s : Bool) (hn : m + h = n) (hz : z ≤ h)
    (hc : k ≤ k' + 2*m*h) (hu : u ≤ u' + (triangle h s).card)
    (hb : Budget (!s) m z k' u') : Budget s n h k u := by
  subst n
  have hs := triangle_count h
  have he : (m+h)^2 = m^2 + 2*m*h + h^2 := by ring
  cases s <;> simp only [Budget,weight,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,if_false,if_true] at hb ⊢ <;> omega

theorem two_square (hh : 0 < h) (l : ℕ) :
    4*h*l+2 ≤ 2*h^2+2*l^2+h+l := by
  rcases Nat.eq_zero_or_pos l with hl|hl
  · subst l
    nlinarith
  have hl' : 2 ≤ h+l := by omega
  rcases le_total h l with hle|hle <;>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle <;> nlinarith [Nat.zero_le (d^2)]

theorem paired_add (s : Bool) (hn : m+h = n) (hm : p+l = m) (hh : 0 < h)
    (hc : k ≤ k' + 2*p*l + 2*m*h + 1) (hu : u ≤ u' + h*l)
    (hb : Budget s p 0 k' u') : Budget s n 0 k u := by
  have he : n^2 = p^2 + 2*p*l + l^2 + 2*m*h + h^2 := by
    rw [← hn,← hm]
    ring
  have hh' : 4*(h*l)+2 ≤ 2*h^2+2*l^2+h+l := by
    rw [← mul_assoc]
    exact two_square hh l
  simp only [Budget,weight,Nat.sub_zero,add_zero,ite_self] at hb ⊢
  omega

end FiniteHilbert.Terminal.Quadrics
