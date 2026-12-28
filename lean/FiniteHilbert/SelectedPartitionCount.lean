import FiniteHilbert.RefinedPartitionCounts
import FiniteHilbert.IndexPartitionTable

/-! Compute the active length filter by removing one partition column. -/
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

def selectedCount (n b d m : ℕ) :=
  if b ≤ m ∧ m ≤ n then exactLengthCount (m-b) d else 0

theorem selectedCount_spec {n b : ℕ} (hn : b ≤ n) (d m : ℕ) : selectedCount n b d m = (selected n b d m).card := by
  rw [selectedCount]
  split
  · rename_i h
    have he : selected n b d m = fullLength (m-b) d := by
      ext L
      rw [selected,Finset.mem_filter,mem_indexPartitions,mem_fullLength]
      exact ⟨fun h ↦ ⟨h.1.1,by omega⟩,fun h ↦ ⟨⟨h.1,by omega⟩,by omega⟩⟩
    rw [he,exactLengthCount_spec]
  rename_i h
  symm
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro L hL
  rw [selected,Finset.mem_filter,mem_indexPartitions] at hL
  omega

theorem Compatible.selected_iff (h : Compatible n b r d) :
    0 < selectedCount n b d m ↔ (refined n b r m).Nonempty := by
  rw [selectedCount_spec h.2.1,Finset.card_pos,h.refined_nonempty]

end FiniteHilbert.Segre.Kronecker
