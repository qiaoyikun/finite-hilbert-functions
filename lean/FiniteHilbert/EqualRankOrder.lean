import FiniteHilbert.IndexOrderType
import FiniteHilbert.MinimalIndexList

/-! Equal normal rank and active dimension recover the regular order in every size. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}

theorem equal_rank_set (hb : b ≤ n) :
    rankStratum n b b = indexSet n (List.replicate (n-b) 0) b := by
  ext x
  constructor
  · intro hx
    obtain ⟨L,r,H,h⟩ := Kronecker.presentation x
    obtain ⟨hl,hc⟩ := h.ranks_iff.mp hx
    have hz := List.count_eq_length.mp (show L.count 0 = L.length by omega)
    have he : L = List.replicate (n-b) 0 :=
      List.eq_replicate_iff.mpr ⟨by omega,fun i hi ↦ (hz i hi).symm⟩
    subst L
    have hd := h.size
    simp only [cost_eq,List.length_replicate,List.sum_replicate,smul_zero] at hd
    have hr : r = b := by omega
    subst r
    exact ⟨H,h⟩
  rintro ⟨H,h⟩
  rw [h.ranks_iff,List.length_replicate,List.count_replicate_self]
  omega

def equalRankOrder (hb : b ≤ n) : RegularClasses b ≃o rankStratum n b b := by
  have hd : n = b + blockSize (List.replicate (n-b) 0) := by
    simp only [cost_eq,List.length_replicate,List.sum_replicate,smul_zero]
    omega
  have hn : ¬ ∃ i ∈ List.replicate (n-b) 0, 0 < i := by simp
  exact (index_order_zero hd hn).choose.trans (OrderIso.setCongr _ _ (equal_rank_set hb).symm)

end FiniteHilbert.Segre.Kronecker
