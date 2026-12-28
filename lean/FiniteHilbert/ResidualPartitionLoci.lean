import FiniteHilbert.ResidualPartitionData
import FiniteHilbert.NearMinimalIndices

/-! Decompose the fixed rank and residual family by partitions, tracking the active dimension. -/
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

theorem residual_nonempty :
    (residualStratum n b r).Nonempty ↔ ∃ d, Compatible n b r d := by
  constructor
  · rintro ⟨x,hb,hr⟩
    change normalRank x = b at hb
    obtain ⟨L,s,H,h⟩ := presentation x
    have he : s = r := h.residual.symm.trans hr
    subst b r
    exact ⟨L.sum,by rw [h.residual]; exact h.compatible⟩
  rintro ⟨d,h⟩
  obtain ⟨L,hl⟩ := h.parts
  exact (h.realize hl).mono (h.subset hl)

theorem Compatible.partition (h : Compatible n b r d) (hx : x ∈ residualStratum n b r) :
    ∃ L ∈ indexPartitions (n-b) d, x ∈ indexSet n (pad (n-b) L) r := by
  obtain ⟨P,s,R,hp⟩ := presentation x
  have hb : normalRank x = b := hx.1
  have hr : s = r := hp.residual.symm.trans hx.2
  subst s
  have hl : P.length = n-b := by have := hp.normal; omega
  have hs : P.sum = d := by have := hp.rank_eq; unfold Compatible at h; omega
  have he := exists_pad P
  rw [hl,hs] at he
  obtain ⟨L,hL,hu⟩ := he
  exact ⟨L,hL,R,hp.reorder hu⟩

theorem Compatible.active (h : Compatible n b r d) (hp : L ∈ indexPartitions (n-b) d)
    (hx : x ∈ indexSet n (pad (n-b) L) r) : activeDim x = b + L.length := by
  obtain ⟨H,hh⟩ := hx
  have he := hh.active
  rw [pad_count hp] at he
  have := (mem_indexPartitions.mp hp).2
  unfold Compatible at h
  omega

theorem Compatible.union (h : Compatible n b r d) :
    residualStratum n b r =
      ⋃ L ∈ indexPartitions (n-b) d, indexSet n (pad (n-b) L) r :=
  Set.Subset.antisymm (by
    intro x hx
    obtain ⟨L,hl,he⟩ := h.partition hx
    exact Set.mem_iUnion₂.mpr ⟨L,hl,he⟩)
    (Set.iUnion₂_subset fun _ hl ↦ h.subset hl)

theorem pad_disjoint (hl : L ∈ indexPartitions c d) (hm : M ∈ indexPartitions c d)
    (hne : L ≠ M) (n r : ℕ) : Disjoint (indexSet n (pad c L) r) (indexSet n (pad c M) r) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_,h⟩ ⟨_,g⟩
  exact hne (pad_unique hl hm (h.perm g))

end FiniteHilbert.Segre.Kronecker
