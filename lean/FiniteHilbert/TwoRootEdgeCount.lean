import FiniteHilbert.ProductEdgeCount
import FiniteHilbert.UnorderedEdgeCount
import FiniteHilbert.TwoRootArrows
import FiniteHilbert.PartitionLayerCounts

/-! Edge counts in the two-root stratum, with and without exchange. -/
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

def partEdges (m : ℕ) := Nat.card (Edges (Nat.Partition m))

def pairEdges (m r : ℕ) :=
  if m = r then partEdges m * partCount m
  else partEdges m * partCount r + partCount m * partEdges r

theorem duo_edges_ne (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) (hne : m ≠ r) :
    inside (Set.range (Function.uncurry (duoNode hm hr hs))) =
    partEdges m * partCount r + partCount m * partEdges r := by
  rw [count_inside (Function.uncurry (duoNode hm hr hs)) (orderedPair hm hr hs hne).injective
    (by rintro ⟨P,Q⟩ ⟨P',Q'⟩; exact ordered_arrow hm hr hs hne),product_count]
  simp only [partEdges,partCount,Nat.card_eq_fintype_card]

theorem duo_edges_eq (hm : 0 < m) (hs : m+m = n) :
    inside (Set.range (Function.uncurry (duoNode hm hm hs))) = partEdges m * partCount m := by
  have he (P Q R S : Nat.Partition m) :
      duoNode hm hm hs P Q = duoNode hm hm hs R S ↔ (P = R ∧ Q = S) ∨ (P = S ∧ Q = R) := by
    simp only [duo_eq_iff,Nat.Partition.ext_iff]
  rw [exchange_count he (unordered_arrow hm hs)]
  rw [partCount,← Nat.card_eq_fintype_card]
  rfl

theorem duo_edges (hm : 0 < m) (hr : 0 < r) (hs : m+r = n) :
    inside (Set.range (Function.uncurry (duoNode hm hr hs))) = pairEdges m r := by
  rw [pairEdges]
  split
  · subst r; exact duo_edges_eq hm hs
  exact duo_edges_ne hm hr hs ‹m ≠ r›

end FiniteHilbert.Segre.Collision
