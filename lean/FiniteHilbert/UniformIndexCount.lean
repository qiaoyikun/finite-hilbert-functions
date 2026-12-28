import FiniteHilbert.ResidualPartitionLoci
import FiniteHilbert.SmallRegularCounts

/-! Count an arbitrary subcollection of residual pieces by its number of partitions. -/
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

theorem uniform_union {ι : Type*} {X : Type*} (V : Finset ι) (C : ι → Set X) (w : ℕ)
    (h : ∀ i ∈ V, (C i).Finite ∧ (C i).ncard = w)
    (hd : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Disjoint (C i) (C j)) :
    (⋃ i ∈ V, C i).ncard = V.card * w := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    have hi' := h i (Finset.mem_insert_self i V)
    have ht := fun j (hj : j ∈ V) ↦ h j (Finset.mem_insert_of_mem hj)
    have hu := ih ht (fun j hj k hk ↦ hd j (Finset.mem_insert_of_mem hj) k
      (Finset.mem_insert_of_mem hk))
    have he : (⋃ j ∈ insert i V, C j) = C i ∪ ⋃ j ∈ V, C j := by
      ext x
      simp
    have hs : Disjoint (C i) (⋃ j ∈ V, C j) := by
      apply Set.disjoint_left.mpr
      intro x hx hz
      obtain ⟨j,hj,hx'⟩ := Set.mem_iUnion₂.mp hz
      have hn : i ≠ j := fun e ↦ hi (e.symm ▸ hj)
      exact Set.disjoint_left.mp
        (hd i (Finset.mem_insert_self i V) j (Finset.mem_insert_of_mem hj) hn) hx hx'
    have hf : (⋃ j ∈ V, C j).Finite := V.finite_toSet.biUnion fun j hj ↦ (ht j hj).1
    rw [he,Set.ncard_union_eq hs hi'.1 hf,hu,hi'.2,Finset.card_insert_of_notMem hi,
      Nat.succ_mul,add_comm]

theorem Compatible.count_selected (h : Compatible n b r d) (hr : r ≤ 3)
    (V : Finset (List ℕ)) (hv : V ⊆ indexPartitions (n-b) d) :
    (⋃ L ∈ V, indexSet n (pad (n-b) L) r).ncard =
      V.card * (regularNumber r + if 0 < d then 1 else 0) := by
  apply uniform_union
  · intro L hl
    have he := h.cost (hv hl)
    refine ⟨(index_finite he).mpr hr,?_⟩
    rw [index_card he hr,regular_small hr]
    simp only [pad_positive (hv hl)]
  exact fun _ hl _ hm hne ↦ pad_disjoint (hv hl) (hv hm) hne _ _

end FiniteHilbert.Segre.Kronecker
