import FiniteHilbert.AlignPairPartitions

/-! The two-root order is the product, with the exchange quotient for equal masses. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {rows other : List (Blocks ℂ)}
open Deformation
variable {S T : NonColumn n}
open scoped PartitionOrder

theorem duo_order (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P P' : Nat.Partition m) (Q Q' : Nat.Partition r) :
    duoNode hm hr hs P' Q' ≤ duoNode hm hr hs P Q ↔
      (partTail P ≤ partTail P' ∧ partTail Q ≤ partTail Q') ∨
      (partTail P ≤ partTail Q' ∧ partTail Q ≤ partTail P') := by
  refine ⟨duo_routes hm hr hs,?_⟩
  rintro (⟨h,k⟩|⟨h,k⟩)
  · exact product_le hm hr hs h k
  have e := cross_equal h k
  subst r
  rw [duo_swap hm hs P' Q']
  exact product_le hm hm hs h k

theorem ordered_le (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) (hne : m ≠ r) :
    duoNode hm hr hs P' Q' ≤ duoNode hm hr hs P Q ↔ P' ≤ P ∧ Q' ≤ Q := by
  constructor
  · intro h
    exact (duo_routes hm hr hs h).resolve_right (fun k ↦ hne (cross_equal k.1 k.2))
  exact fun h ↦ product_le hm hr hs h.1 h.2

theorem unordered_le (hm : 0 < m) (hs : m+m = n) (P Q P' Q' : Nat.Partition m) :
    duoNode hm hm hs P' Q' ≤ duoNode hm hm hs P Q ↔
      (P' ≤ P ∧ Q' ≤ Q) ∨ (Q' ≤ P ∧ P' ≤ Q) :=
  duo_order hm hm hs _ _ _ _

end FiniteHilbert.Segre.Collision
