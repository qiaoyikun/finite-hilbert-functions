import FiniteHilbert.IndexPartitions
import FiniteHilbert.ResidualSizeStrata

/-! Recognize exactly which ranks, residual dimensions and index sums occur. -/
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
open BinaryForms.Exact
variable {c d : ℕ}

def Compatible (n b r d : ℕ) := 2 ≤ b ∧ b ≤ n ∧ b = r+2*d ∧ (d = 0 ∨ b < n)

theorem Compatible.parts (h : Compatible n b r d) : (indexPartitions (n-b) d).Nonempty := by
  unfold Compatible at h
  by_cases hd : d = 0
  · exact ⟨[],mem_indexPartitions.mpr ⟨⟨by simp,by simp [List.Sorted],hd.symm⟩,by simp⟩⟩
  exact ⟨[d],mem_indexPartitions.mpr ⟨⟨by simp; omega,by simp [List.Sorted],by simp⟩,by simp; omega⟩⟩

theorem pad_positive (h : L ∈ indexPartitions c d) :
    (∃ k ∈ pad c L, 0 < k) ↔ 0 < d := by
  rw [← pad_sum h]
  generalize pad c L = P
  induction P with
  | nil => simp
  | cons k P ih =>
    rw [List.sum_cons,Nat.add_pos_iff_pos_or_pos,← ih]
    simp [or_and_right,exists_or]

theorem Compatible.cost (h : Compatible n b r d) (hp : L ∈ indexPartitions (n-b) d) :
    n = r + blockSize (pad (n-b) L) := by
  rw [cost_eq,pad_length hp,pad_sum hp]
  unfold Compatible at h
  omega

theorem Compatible.realize (h : Compatible n b r d) (hp : L ∈ indexPartitions (n-b) d) :
    (indexSet n (pad (n-b) L) r).Nonempty := by
  refine index_nonempty.mpr ⟨h.cost hp,?_⟩
  rw [pad_positive hp]
  unfold Compatible at h
  omega

theorem Compatible.subset (h : Compatible n b r d) (hp : L ∈ indexPartitions (n-b) d) :
    indexSet n (pad (n-b) L) r ⊆ residualStratum n b r := by
  rintro x ⟨H,hx⟩
  refine ⟨?_,hx.residual⟩
  change normalRank x = b
  rw [hx.rank_eq,pad_sum hp]
  exact h.2.2.1.symm

theorem Presents.compatible (h : Presents L H x) : Compatible n (normalRank x) r L.sum := by
  refine ⟨rank_min x,(normal_active x).trans (active_le x),h.rank_eq,?_⟩
  have := h.normal
  cases L with
  | nil => exact .inl rfl
  | cons k L => rw [List.length_cons] at this; exact .inr (by omega)

end FiniteHilbert.Segre.Kronecker
