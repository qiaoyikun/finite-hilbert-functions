import FiniteHilbert.OneRootArrows

/-! At two fixed roots the multiplicity interval is a product of dominance orders. -/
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

theorem duo_fixed (m r : ℕ) :
    FixedTotals (m+r) (Function.uncurry (atPair 0 1 (m := m) (r := r))) where
  pos p := duo_valid _ _ _ _
  dim p := duo_size _ _ _ _
  compare := by
    rintro ⟨P,Q⟩ ⟨P',Q'⟩
    change Dominates (atPair 0 1 P Q) (atPair 0 1 P' Q') ↔ P' ≤ P ∧ Q' ≤ Q
    rw [partition_profile,partition_profile]
    constructor
    · intro h
      rw [← duo_first P Q,← duo_first P' Q',← duo_second P Q,← duo_second P' Q']
      exact ⟨h 0,h 1⟩
    rintro ⟨h,k⟩ t j
    simp only [atPair,profile_append,label_profile]
    exact Nat.add_le_add (by split; exact h j; exact le_rfl) (by split; exact k j; exact le_rfl)
  full := by
    rintro ⟨P,Q⟩ L hv he
    obtain ⟨P',Q',h⟩ := partition_pair (m := m) (r := r) rfl hv (zero_ne_one : (0:ℂ) ≠ 1)
      (by funext t; rw [he]; simp [Function.uncurry,atPair,total_append,label_total,weights])
    exact ⟨(P',Q'),h⟩

theorem product_le (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (h : P' ≤ P) (k : Q' ≤ Q) :
    duoNode hm hr hs P' Q' ≤ duoNode hm hr hs P Q :=
  dominance_le (duo_rep _ _ _ _ _) (duo_rep _ _ _ _ _)
    (((duo_fixed m r).compare (P,Q) (P',Q')).mpr ⟨h,k⟩)

theorem product_cover (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (h : P' ≤ P) (k : Q' ≤ Q) :
    duoNode hm hr hs P' Q' ⋖ duoNode hm hr hs P Q ↔
    (partitionEdge P P' ∧ Q' = Q) ∨ (partitionEdge Q Q' ∧ P' = P) := by
  subst n
  exact ((duo_fixed m r).cover (p := (P,Q)) (q := (P',Q'))
    (duo_rep hm hr rfl _ _) (duo_rep hm hr rfl _ _) ⟨h,k⟩).trans Prod.covBy_iff

end FiniteHilbert.Segre.Collision
