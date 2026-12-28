import FiniteHilbert.SymmetryModel
import FiniteHilbert.CompareOrders

/-!
# Counting all order isomorphisms from the two diagram sizes

The ambiguous pair (9,11) always gives a rigid order. The symmetry
count itself therefore uses just the numbers of vertices and covers.
-/

open HilbertModality
namespace FiniteHilbert.Symmetry

variable {H K : HF}

/-- Number of independent involutions. -/
def bits (p : ℕ × ℕ) :=
  if p = (10,13) then 3 else
  if p = (5,5) ∨ p = (6,6) ∨ p = (13,22) ∨ p = (14,24) then 1 else 0

theorem bits_row (r : Row H) : bits r.numbers = rank r.orderShape := by
  cases r <;> try rfl
  case f4long t s ht hs =>
    rw [Row.numbers,Row.orderShape]
    by_cases h : t = 1
    · subst t; rfl
    simp only [if_neg h,rank]
    by_cases h₂ : t = 2
    · subst t; rfl
    by_cases h₃ : t = 3
    · subst t; rfl
    have he : 24 < (t+1)^2+(t+1)-1 := by
      rw [pow_two]
      have := Nat.mul_le_mul_left (t+1) (show 5 ≤ t+1 by omega)
      omega
    simp only [bits,Prod.mk.injEq]
    split_ifs <;> omega
  all_goals simp only [Row.orderShape,Row.numbers,rank,bits,Prod.mk.injEq]
  all_goals split_ifs <;> omega

theorem by_counts (r : Row H) : Nat.card (Classes H ≃o Classes H) =
    2^bits (Nat.card (Classes H),coverCount (Classes H)) := by
  rw [size r,← bits_row r, r.counts.vertices,r.counts.covers]

def automorphisms? (H : HF) : Option ℕ :=
  (Calculator.order? H).map fun t ↦ 2^rank t

def isomorphisms? (H K : HF) : Option ℕ := do
  let a ← Calculator.order? H
  let b ← Calculator.order? K
  return if a = b then 2^rank a else 0

theorem automorphisms_correct (r : Row H) :
    automorphisms? H = some (Nat.card (Classes H ≃o Classes H)) := by
  rw [automorphisms?,Calculator.order_of_row r,size r]
  rfl

theorem isomorphisms_correct (r : Row H) (s : Row K) :
    isomorphisms? H K = some (Nat.card (Classes H ≃o Classes K)) := by
  rw [isomorphisms?,Calculator.order_of_row r,Calculator.order_of_row s,number r s]
  rfl

theorem isomorphisms_defined (H K : HF) :
    (isomorphisms? H K).isSome ↔
      (Nonempty (Classes H) ∧ Finite (Classes H)) ∧
      (Nonempty (Classes K) ∧ Finite (Classes K)) := by
  rw [← Calculator.order_isSome,← Calculator.order_isSome]
  cases h : Calculator.order? H <;> cases k : Calculator.order? K <;>
    simp [isomorphisms?,h,k]

end FiniteHilbert.Symmetry
