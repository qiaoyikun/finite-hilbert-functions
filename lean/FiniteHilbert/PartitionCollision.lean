import FiniteHilbert.PairCollisionCover
import FiniteHilbert.AddPartitions

/-! Every two-root vertex has one explicit outgoing arrow to the one-root layer. -/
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

def combined (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) : NonColumn n :=
  ⟨sumPartition hs P Q,sum_noncolumn hm hr hs P Q⟩

theorem combined_arrow (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) :
    oneNode (combined hm hr hs P Q) ⋖ duoNode hm hr hs P Q :=
  (cross_cover hm hr hs P Q _).mpr (tail_add hs P Q).symm

theorem combined_iff (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) (S : NonColumn n) :
    oneNode S ⋖ duoNode hm hr hs P Q ↔ S = combined hm hr hs P Q :=
  ⟨fun h ↦ cross_unique hm hr hs h (combined_arrow hm hr hs P Q),
    fun e ↦ e.symm ▸ combined_arrow hm hr hs P Q⟩

theorem combined_order (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) (S : NonColumn n) :
    oneNode S ≤ duoNode hm hr hs P Q ↔ oneNode S ≤ oneNode (combined hm hr hs P Q) := by
  rw [cross_order,one_order,combined]
  simp [tail_add]

end FiniteHilbert.Segre.Collision
