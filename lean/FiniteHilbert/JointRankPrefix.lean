import FiniteHilbert.FiniteRankCounts

/-! Put the two possible lists into the common-prefix form needed by the comparison test. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}

def rankPrefix (n b m : ℕ) := shortIndices (n-m) (m-b-1)

theorem index_reorder (n r : ℕ) (h : L.Perm M) : indexSet n L r = indexSet n M r := by
  ext x
  constructor
  · rintro ⟨H,hx⟩
    exact ⟨H,hx.reorder h⟩
  rintro ⟨H,hx⟩
  exact ⟨H,hx.reorder h.symm⟩

theorem rank_append_one (n : ℕ) (hm : b < m) :
    (rankPrefix n b m ++ [1]).Perm (shortIndices (n-m) (m-b)) := by
  apply (List.perm_append_singleton _ _).trans
  have hh := short_one (List.Perm.refl (rankPrefix n b m))
  rw [show m-b-1+1 = m-b by omega] at hh
  exact hh

theorem Fits.pair_lists (h : Fits n b m) (hm : b < m)
    (he : 3*b-2*m = s) (hd : s = r+2) (hr : r ≤ 1) :
    n = s + blockSize (rankPrefix n b m ++ [1]) ∧
    rankStratum n b m =
      indexSet n (rankPrefix n b m ++ [1]) s ∪ indexSet n (rankPrefix n b m ++ [2]) r := by
  have hp := rank_append_one n hm
  constructor
  · have hc := h.cost
    rw [cost_eq] at hc
    rw [cost_eq,hp.length_eq,hp.sum_eq,← he]
    exact hc
  rw [index_reorder n _ hp,index_reorder n _ (List.perm_append_singleton 2 _),
    show r = 3*b-2*m-2 by omega,← he]
  exact Set.Subset.antisymm
    (fun _ hx ↦ (finite_lists hx (by omega)).imp_right (fun q ↦ q.2.2))
    (Set.union_subset h.short (h.second hm))

end FiniteHilbert.Segre.Kronecker
