import FiniteHilbert.RankFiniteness
import FiniteHilbert.StableRankIdeal

/-! Compute spectra between the active regular part and the full closed ideal. -/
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

def exactRank (n b : ℕ) := {x : Classes [1,n,2] | normalRank x = b}

theorem exact_constructible (n b : ℕ) : Moduli.Constructible (exactRank n b) :=
  Moduli.constructible_locallyClosed (exact_locallyClosed normalRank (normal_closed n 2) b)

theorem exact_nonempty : (exactRank n b).Nonempty ↔ 2 ≤ b ∧ b ≤ n := by
  constructor
  · rintro ⟨x,hx⟩
    change normalRank x = b at hx
    exact ⟨(rank_min x).trans_eq hx,hx ▸ (normal_active x).trans (active_le x)⟩
  rintro ⟨hb,hn⟩
  obtain ⟨x,hr,_⟩ := rank_nonempty.mpr (show Fits n b b by unfold Fits; omega)
  exact ⟨x,hr⟩

theorem rank_ideal_bound (hx : x ∈ rankIdeal n b) : count K x ≤ b-3 := by
  have he := rank_stratum_bound (m := activeDim x) (b := normalRank x) K
    (show x ∈ rankStratum n (normalRank x) (activeDim x) from ⟨rfl,rfl⟩)
  have := normal_active x
  change normalRank x ≤ b at hx
  omega

theorem between_spectrum {C : Set (Classes [1,n,2])} (hb : 2 ≤ b) (hn : b ≤ n)
    (hl : rankStratum n b b ⊆ C) (hu : C ⊆ rankIdeal n b) (j : ℕ) :
    (∃ x ∈ C, count K x = j) ↔ j ≤ b-3 ∧ Available K j := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨rank_ideal_bound K (hu hx),count_available K _⟩
  rintro ⟨hj,ha⟩
  have he : Fits n b b := by unfold Fits; omega
  obtain ⟨x,hx,hc⟩ := (rank_stratum_spectrum K he j).mpr ⟨by omega,ha⟩
  exact ⟨x,hl hx,hc⟩

theorem exact_spectrum (hb : 2 ≤ b) (hn : b ≤ n) (j : ℕ) :
    (∃ x ∈ exactRank n b, count K x = j) ↔ j ≤ b-3 ∧ Available K j :=
  between_spectrum K hb hn (fun _ hx ↦ hx.1) (fun _ hx ↦ le_of_eq hx) j

theorem exact_dimension (hb : 2 ≤ b) (hn : b ≤ n) :
    affineDim (code '' exactRank n b) = natDim (b-3) :=
  dimension_of_available (exact_constructible n b) (fun k ↦ exact_spectrum k hb hn)

end FiniteHilbert.Segre.Kronecker
