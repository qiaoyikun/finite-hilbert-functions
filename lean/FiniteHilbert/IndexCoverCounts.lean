import FiniteHilbert.AdjoinedBottomEdges
import FiniteHilbert.IndexOrderType
import FiniteHilbert.RegularCoverNumbers

/-! Compute the internal and ambient cover counts in every finite fixed-index order. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Collision Compression
open scoped Classical
variable {n r : ℕ} {x y : Classes [1,n,2]} {u v : Classes [1,r,2]}
  {L : List ℕ} {P : Blocks ℂ} {rows : List (Blocks ℂ)}

theorem index_edges (hd : n = r + blockSize L) (hr : r ≤ 3) :
    coverCount (indexSet n L r) = regularEdges r +
      if 2 ≤ r ∧ ∃ k ∈ L, 0 < k then 1 else 0 := by
  by_cases hk : ∃ k ∈ L, 0 < k
  · obtain ⟨e,_,_⟩ := index_order_positive hd hk
    haveI := Set.finite_coe_iff.mpr ((index_finite hd).mpr hr)
    haveI := Finite.of_injective e e.injective
    rw [← coverCount_congr e]
    by_cases h : 2 ≤ r
    · let p : RegularClasses r := ⟨leastRegular h,(least_regular h).1⟩
      have hl (a : RegularClasses r) : p ≤ a := (least_regular h).2 a.property
      rw [withBot_edges hl,regular_edges_small hr,if_pos ⟨h,hk⟩]
    haveI : IsEmpty (RegularClasses r) := ⟨fun a ↦ h (regular_size a.property)⟩
    rw [withBot_no_edges,if_neg (fun g ↦ h g.1)]
    simp [regularEdges,show r ≠ 2 by omega,show r ≠ 3 by omega]
  obtain ⟨e,_⟩ := index_order_zero hd hk
  rw [← coverCount_congr e,regular_edges_small hr,if_neg (fun g ↦ hk g.2),add_zero]

theorem index_ambient_edges (hd : n = r + blockSize L) (hr : r ≤ 3) :
    inside (indexSet n L r) = regularEdges r +
      if 2 ≤ r ∧ ∃ k ∈ L, 0 < k then 1 else 0 := by
  have he := count_inside (Subtype.val : indexSet n L r → Classes [1,n,2])
    Subtype.val_injective index_arrow
  rw [Subtype.range_val] at he
  exact he.trans (index_edges hd hr)

end FiniteHilbert.Segre.Kronecker
