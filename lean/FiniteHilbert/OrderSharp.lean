import FiniteHilbert.OrderMultiplicity

/-!
# Sharp inverse multiplicity outside the one-vertex order

The F3 chain has strictly greater algebra length than the chain
without tail in F4 at the same number of vertices. The only triples
with more than two preimages are therefore forced by the small rows.
-/

open HilbertModality FiniteHilbert.OrderShape
namespace FiniteHilbert.Inverse

theorem missing_later {n : ℕ} (h : 3 ≤ n) : 2*n+1 < n+quadratic n := by
  unfold quadratic
  have := Nat.mul_le_mul_left (n+1) h
  omega

theorem bonus_bound (l : ℕ) (d : OrderShape)
    (h₇ : ¬(l = 7 ∧ d = .chain 3)) (h₉ : ¬(l = 9 ∧ d = .chain 3)) : bonus l d ≤ 1 := by
  cases d <;> simp only [bonus]
  case chain n =>
    by_cases h : n = 3
    · subst n
      simp only [and_true] at h₇ h₉
      rw [show quadratic 3 = 6 by decide]
      split_ifs <;> omega
    by_cases k : n = 7
    · subst n
      rw [show quadratic 7 = 28 by decide]
      split_ifs <;> omega
    simp only [if_neg (show ¬(n = 3 ∧ 7 ≤ l) by tauto),
      if_neg (show ¬(n = 3 ∧ l = 9) by tauto), if_neg (show ¬(n = 7 ∧ l = 16) by tauto)]
    by_cases hm : 3 ≤ n
    · have := missing_later hm
      split_ifs <;> omega
    simp only [if_neg (show ¬(3 ≤ n ∧ l = n + quadratic n) by tauto)]
    split <;> decide
  all_goals first | decide | (split <;> decide)

theorem ordinary_bound {l v e : ℕ} (hv : v ≠ 1)
    (h₇ : (l,v,e) ≠ (7,3,2)) (h₉ : (l,v,e) ≠ (9,3,2)) :
    (fibre l v e).card ≤ 2 := by
  by_cases hp : 0 < (fibre l v e).card
  · obtain ⟨d,h,he⟩ := (fibre_pos l v e).mp hp
    rw [count_for h he hv]
    apply Nat.succ_le_succ
    apply bonus_bound
    · rintro ⟨rfl,rfl⟩
      exact h₇ (congrArg (Prod.mk 7) he.symm)
    · rintro ⟨rfl,rfl⟩
      exact h₉ (congrArg (Prod.mk 9) he.symm)
  omega

theorem three_at_seven : (fibre 7 3 2).card = 3 := by
  rw [fibre_card]
  decide

theorem four_at_nine : (fibre 9 3 2).card = 4 := by
  rw [fibre_card]
  decide

/-- Exactly two triples exceed multiplicity two, with the specified counts. -/
theorem sharp {l v e : ℕ} (hv : v ≠ 1) :
    ((l,v,e) = (7,3,2) ∧ (fibre l v e).card = 3) ∨
    ((l,v,e) = (9,3,2) ∧ (fibre l v e).card = 4) ∨
    (fibre l v e).card ≤ 2 := by
  by_cases h₇ : (l,v,e) = (7,3,2)
  · refine .inl ⟨h₇,?_⟩
    simp only [Prod.mk.injEq] at h₇
    obtain ⟨rfl,rfl,rfl⟩ := h₇
    exact three_at_seven
  by_cases h₉ : (l,v,e) = (9,3,2)
  · refine .inr (.inl ⟨h₉,?_⟩)
    simp only [Prod.mk.injEq] at h₉
    obtain ⟨rfl,rfl,rfl⟩ := h₉
    exact four_at_nine
  exact .inr (.inr (ordinary_bound hv h₇ h₉))

theorem attained (l : ℕ) (hl : 10 ≤ l) : (fibre l 3 2).card = 2 := by
  have ha : allowed l (.chain 3) := .inr ⟨by decide,by omega⟩
  rw [count_for ha (show numbers (.chain 3) = (3,2) from rfl) (by decide)]
  simp [bonus,quadratic, show 7 ≤ l by omega, show l ≠ 7 by omega, show l ≠ 9 by omega]

end FiniteHilbert.Inverse
