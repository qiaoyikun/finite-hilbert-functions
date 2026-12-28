import FiniteHilbert.FixedMultiplicityCovers
import FiniteHilbert.OneRootLayer
import FiniteHilbert.RecoverPartitions

/-! The induced one-root arrows coincide with ordinary partition covers. -/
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

theorem single_fixed (n : ℕ) : FixedTotals n (atLabel 0 (m := n)) where
  pos := label_valid 0
  dim := label_size 0
  compare P Q := by
    rw [partition_profile]
    constructor
    · intro h
      rw [← atProfile 0 P,← atProfile 0 Q]
      exact h 0
    intro h t j
    rw [label_profile,label_profile]
    split
    · exact h j
    exact le_rfl
  full P L hv he := partition_single hv (fun t ↦ by rw [he,label_total])

theorem edge_block (P Q : Nat.Partition m) :
    partitionEdge P Q ↔ BlockCover (atLabel 0 P) (atLabel 0 Q) :=
  (single_fixed m).profile_cover.symm.trans
    (block_cover_iff (label_valid _ _) (label_valid _ _) (by rw [label_size,label_size]))

theorem one_arrow (P Q : NonColumn n) :
    oneNode Q ⋖ oneNode P ↔ partitionEdge P.val Q.val := by
  constructor
  · intro h
    exact ((single_fixed n).cover (one_rep P) (one_rep Q) ((one_order P Q).mp h.le)).mp h
  intro h
  exact ((single_fixed n).cover (one_rep P) (one_rep Q) (CovBy.le h)).mpr h

end FiniteHilbert.Segre.Collision
