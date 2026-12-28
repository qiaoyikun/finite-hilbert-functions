import FiniteHilbert.ResidualPartitionCounts

/-! Fix the number of active variables by filtering partitions by length. -/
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

def refined (n b r m : ℕ) := residualStratum n b r ∩ rankStratum n b m

def selected (n b d m : ℕ) := (indexPartitions (n-b) d).filter fun L ↦ b + L.length = m

theorem refined_locallyClosed (n b r m : ℕ) : IsLocallyClosed (refined n b r m) :=
  (residual_locallyClosed _ _ _).inter (rank_locallyClosed n 2 b m)

theorem Compatible.refined_union (h : Compatible n b r d) (m : ℕ) :
    refined n b r m = ⋃ L ∈ selected n b d m, indexSet n (pad (n-b) L) r := by
  ext x
  constructor
  · rintro ⟨hx,_,hm⟩
    obtain ⟨L,hl,he⟩ := h.partition hx
    exact Set.mem_iUnion₂.mpr ⟨L,Finset.mem_filter.mpr ⟨hl,(h.active hl he).symm.trans hm⟩,he⟩
  intro hx
  obtain ⟨L,hl,he⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hl
  have hs := h.subset hp he
  exact ⟨hs,hs.1,(h.active hp he).trans hm⟩

theorem Compatible.refined_nonempty (h : Compatible n b r d) :
    (refined n b r m).Nonempty ↔ (selected n b d m).Nonempty := by
  rw [h.refined_union]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨L,hl,_⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨L,hl⟩
  rintro ⟨L,hl⟩
  obtain ⟨x,hx⟩ := h.realize (Finset.mem_filter.mp hl).1
  exact ⟨x,Set.mem_iUnion₂.mpr ⟨L,hl,hx⟩⟩

theorem Compatible.refined_card (h : Compatible n b r d) (hr : r ≤ 3) (m : ℕ) :
    (refined n b r m).ncard = (selected n b d m).card *
      (regularNumber r + if 0 < d then 1 else 0) := by
  rw [h.refined_union]
  exact h.count_selected hr _ (Finset.filter_subset _ _)

theorem refined_spectrum (hn : (refined n b r m).Nonempty) (j : ℕ) :
    (∃ x ∈ refined n b r m, count K x = j) ↔ j ≤ r-3 ∧ Available K j := by
  obtain ⟨d,h⟩ := residual_nonempty.mp (hn.mono Set.inter_subset_left)
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨residual_bound K hx.1,count_available K _⟩
  intro hj
  obtain ⟨L,hl⟩ := h.refined_nonempty.mp hn
  obtain ⟨x,hx,he⟩ := (index_spectrum K (h.realize (Finset.mem_filter.mp hl).1) j).mpr hj
  rw [h.refined_union]
  exact ⟨x,Set.mem_iUnion₂.mpr ⟨L,hl,hx⟩,he⟩

theorem refined_dimension (hn : (refined n b r m).Nonempty) :
    affineDim (code '' refined n b r m) = natDim (r-3) :=
  dimension_of_available (Moduli.constructible_locallyClosed (refined_locallyClosed _ _ _ _))
    (fun k ↦ refined_spectrum k hn)

theorem refined_continuum (hn : (refined n b r m).Nonempty) (hr : 4 ≤ r) :
    Nonempty (↥(refined n b r m) ≃ ℂ) := by
  have hc := Moduli.constructible_locallyClosed (refined_locallyClosed n b r m)
  exact hc.continuum fun hf ↦ (show r - 3 ≠ 0 by omega)
    ((finite_of_spectrum hc (fun k ↦ refined_spectrum k hn)).mp hf)

end FiniteHilbert.Segre.Kronecker
