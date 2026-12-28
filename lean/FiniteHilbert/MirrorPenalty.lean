import FiniteHilbert.QuadraticBudget

/-!
# The extra cost of a pair of opposite eigenvalues

If the two kernel dimensions are h and l, the loss in the doubled
bound is 2(h-l)²+h+l-2. This estimate allows zero as another
eigenvalue and includes the case of a missing opposite eigenvalue.
-/
namespace FiniteHilbert.Terminal.Quadrics

variable {n m p h l z y k u k' u' : ℕ}

theorem mirror_add (hn : m+h = n) (hm : p+l = m)
    (hy : y ≤ z) (hz : z ≤ n)
    (hc : k ≤ k' + 2*p*l + 2*m*h + 1) (hu : u ≤ u' + h*l)
    (hb : Budget false p y k' u') :
    2*(k+2*u) + (n-z) + 2*(h^2+l^2) + h+l ≤ 2*(n^2+n) + 4*(h*l)+2 := by
  have he : n^2 = p^2 + 2*p*l + l^2 + 2*m*h + h^2 := by
    rw [← hn,← hm]
    ring
  simp only [Budget,weight,Bool.false_eq_true,if_false] at hb
  omega

theorem penalty (h l : ℕ) : 2*h + 4*(h*l) ≤ 2*(h^2+l^2)+h+l := by
  rcases lt_or_ge l h with hl|hl
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
    nlinarith [Nat.zero_le (d^2)]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  nlinarith [Nat.zero_le (d^2)]

theorem penalty_zero (hh : 0 < h) (he : 2*(h^2+l^2)+h+l ≤ 4*(h*l)+2) :
    h = 1 ∧ l = 1 := by
  have := penalty h l
  have ha : h = 1 := by omega
  subst h
  constructor
  · rfl
  nlinarith

end FiniteHilbert.Terminal.Quadrics
