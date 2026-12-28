import FiniteHilbert.SelectedPartitionCount

/-! Check feasibility by integer comparisons before evaluating partition numbers. -/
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

theorem partition_positive : 0 < lengthCount c d ↔ d = 0 ∨ 0 < c := by
  rw [lengthCount_spec,Finset.card_pos]
  constructor
  · rintro ⟨L,hL⟩
    obtain ⟨hv,hl⟩ := mem_indexPartitions.mp hL
    rcases L with _ | ⟨k,L⟩
    · exact .inl hv.sum.symm
    rw [List.length_cons] at hl
    exact .inr (by omega)
  rintro (rfl|hc)
  · exact ⟨[],mem_indexPartitions.mpr ⟨⟨by simp,by simp [List.Sorted],rfl⟩,by simp⟩⟩
  by_cases h : d = 0
  · subst d
    exact ⟨[],mem_indexPartitions.mpr ⟨⟨by simp,by simp [List.Sorted],rfl⟩,by simp⟩⟩
  exact ⟨[d],mem_indexPartitions.mpr ⟨⟨by simp; omega,by simp [List.Sorted],by simp⟩,by simp; omega⟩⟩

def FitsLength (n b d m : ℕ) := b ≤ m ∧ m ≤ n ∧ m-b ≤ d ∧ (m = b → d = 0)

instance (n b d m : ℕ) : Decidable (FitsLength n b d m) := by unfold FitsLength; infer_instance

theorem selected_positive : 0 < selectedCount n b d m ↔ FitsLength n b d m := by
  unfold selectedCount exactLengthCount FitsLength
  split_ifs
  · rw [partition_positive]
    omega
  all_goals omega

theorem Compatible.fitsLength (h : Compatible n b r d) :
    (refined n b r m).Nonempty ↔ FitsLength n b d m :=
  h.selected_iff.symm.trans selected_positive

end FiniteHilbert.Segre.Kronecker
