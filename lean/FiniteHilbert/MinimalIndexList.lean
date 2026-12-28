import FiniteHilbert.PencilActiveBound
import FiniteHilbert.LocallyClosedRanks

/-! Use only indices zero and one to realize the sharp residual size. -/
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

def Fits (n b m : ℕ) := 2 ≤ b ∧ b ≤ m ∧ m ≤ n ∧ 2*m ≤ 3*b

def shortIndices (z a : ℕ) := List.replicate z 0 ++ List.replicate a 1

theorem short_length (z a : ℕ) : (shortIndices z a).length = z+a := by
  simp [shortIndices]

theorem short_count (z a : ℕ) : (shortIndices z a).count 0 = z := by
  simp [shortIndices,List.count_replicate]

theorem short_cost (z a : ℕ) : blockSize (shortIndices z a) = z + 3*a := by
  rw [cost_eq,short_length]
  simp [shortIndices,List.sum_replicate]
  omega

theorem short_positive : (∃ k ∈ shortIndices z a, 0 < k) ↔ 0 < a := by
  simp only [shortIndices,List.mem_append,List.mem_replicate]
  constructor
  · rintro ⟨k,hk,hp⟩
    omega
  intro h
  exact ⟨1,.inr ⟨h.ne',rfl⟩,by decide⟩

theorem Presents.ranks_iff (h : Presents L H x) :
    x ∈ rankStratum n b m ↔ b + L.length = n ∧ m + L.count 0 = n := by
  have := h.normal
  have := h.active
  change normalRank x = b ∧ activeDim x = m ↔ _
  omega

theorem Fits.cost (h : Fits n b m) :
    n = 3*b-2*m + blockSize (shortIndices (n-m) (m-b)) := by
  rw [short_cost]
  unfold Fits at h
  omega

theorem Fits.short (h : Fits n b m) :
    indexSet n (shortIndices (n-m) (m-b)) (3*b-2*m) ⊆ rankStratum n b m := by
  rintro x ⟨H,hx⟩
  rw [hx.ranks_iff,short_length,short_count]
  unfold Fits at h
  omega

end FiniteHilbert.Segre.Kronecker
