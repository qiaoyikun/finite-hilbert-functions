import FiniteHilbert.FiniteRankLists
import FiniteHilbert.SmallRegularCounts

/-! Count the two disjoint contributions to every finite joint rank stratum. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
open Parameters
variable {u : Classes [1,r,2]} (K : Subfield ℂ)
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}
open Determinants
variable {b a z : ℕ}

theorem Fits.second_cost (h : Fits n b m) (hm : b < m) (ht : 2 ≤ 3*b-2*m) :
    n = 3*b-2*m-2 + blockSize (2 :: shortIndices (n-m) (m-b-1)) := by
  rw [cost_cons,short_cost]
  unfold Fits at h
  omega

theorem Fits.second (h : Fits n b m) (hm : b < m) :
    indexSet n (2 :: shortIndices (n-m) (m-b-1)) (3*b-2*m-2) ⊆ rankStratum n b m := by
  rintro x ⟨H,hx⟩
  rw [hx.ranks_iff,List.count_cons,List.length_cons,short_count,short_length]
  norm_num
  unfold Fits at h
  omega

theorem second_card (h : Fits n b m) (hm : b < m) (ht : 2 ≤ 3*b-2*m) (hf : 3*b-2*m ≤ 3) :
    (indexSet n (2 :: shortIndices (n-m) (m-b-1)) (3*b-2*m-2)).ncard = 1 := by
  have h2 : ∃ k ∈ 2 :: shortIndices (n-m) (m-b-1), 0 < k := ⟨2,by simp,by decide⟩
  rw [index_card (h.second_cost hm ht) (by omega),if_pos h2,regular_empty (by omega),
    Set.ncard_empty,zero_add]

def rankNumber (b m : ℕ) :=
  regularNumber (3*b-2*m) + (if b < m then 1 else 0) +
    if b < m ∧ 2 ≤ 3*b-2*m then 1 else 0

theorem rank_card (h : Fits n b m) (ht : 3*b-2*m ≤ 3) :
    (rankStratum n b m).ncard = rankNumber b m := by
  let A := indexSet n (shortIndices (n-m) (m-b)) (3*b-2*m)
  let B := indexSet n (2 :: shortIndices (n-m) (m-b-1)) (3*b-2*m-2)
  have ha : A.ncard = regularNumber (3*b-2*m) + if b < m then 1 else 0 := by
    unfold A
    rw [index_card h.cost ht,regular_small ht]
    simp only [short_positive,show 0 < m-b ↔ b < m by omega]
  rw [rankNumber,← ha]
  by_cases he : b < m ∧ 2 ≤ 3*b-2*m
  · have hab : rankStratum n b m = A ∪ B :=
      Set.Subset.antisymm (fun _ hx ↦ (finite_lists hx ht).imp_right (fun v ↦ v.2.2))
        (Set.union_subset h.short (h.second he.1))
    have hd : Disjoint A B := size_disjoint (by omega) _ _ _
    have hf : A.Finite := (index_finite h.cost).mpr ht
    have hg : B.Finite := (index_finite (h.second_cost he.1 he.2)).mpr (by omega)
    rw [hab,Set.ncard_union_eq hd hf hg,if_pos he]
    exact congrArg (A.ncard + ·) (second_card h he.1 he.2 ht)
  have heq : rankStratum n b m = A := Set.Subset.antisymm
    (fun _ hx ↦ (finite_lists hx ht).resolve_right fun v ↦ he ⟨v.1,v.2.1⟩) h.short
  rw [heq,if_neg he,add_zero]

end FiniteHilbert.Segre.Kronecker
