import FiniteHilbert.CyclicDominance
import FiniteHilbert.RegularRecordOrder

/-! For one block at each source root, it suffices to compare total multiplicities. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}

theorem Thin.ranked (ht : Thin L) (hx : Represents L x) : Ranked [L] := by
  have h := admissible_size hx.properties.1
  have hn : L ≠ [] := by
    intro he
    rw [he,size_nil] at h
    omega
  exact .cons hn hx.properties.1.1 ht (by simp) .nil

theorem joined_single (L : Blocks ℂ) (f : ℂ → ℂ) : joined [L] f = pack (Collision.relabel L f) := by
  simp [joined,mergeRows]

theorem Thin.regular_iff (ht : Thin L) (hx : Represents L x) (hy : Represents M y) :
    y ≤ x ↔ ∃ f, Allowed L f ∧ total (Collision.relabel L f) = total M := by
  rw [(ht.ranked hx).regular_iff (by simp : L.Perm [L].flatten) hx hy]
  apply exists_congr
  intro g
  apply and_congr_right
  intro _
  have hv := relabel_valid hx.properties.1.1 g
  have hs : size (pack (Collision.relabel L g)) = size M := by
    rw [pack_size hv,relabel_size,hx.properties.2,hy.properties.2]
  rw [joined_single,(show Thin (pack (Collision.relabel L g)) from thin_row ..).dominates
    (pack_valid hv) hs,show total (pack (Collision.relabel L g)) = total (Collision.relabel L g) from
      funext (pack_total _)]

end FiniteHilbert.Segre.Collision
