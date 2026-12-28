import FiniteHilbert.MinimalIndexList

/-! Determine the admissible pairs of ranks and their complete parameter spectra. -/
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

theorem Fits.witness (h : Fits n b m) :
    (indexSet n (shortIndices (n-m) (m-b)) (3*b-2*m)).Nonempty := by
  refine index_nonempty.mpr ⟨h.cost,?_⟩
  rw [short_positive]
  unfold Fits at h
  omega

theorem rank_nonempty : (rankStratum n b m).Nonempty ↔ Fits n b m := by
  constructor
  · rintro ⟨x,hr,ha⟩
    have := rank_min x
    have := normal_active x
    have := active_le x
    have := active_bound x
    unfold Fits
    omega
  exact fun h ↦ h.witness.mono h.short

theorem rank_stratum_bound (hx : x ∈ rankStratum n b m) :
    count K x ≤ 3*b-2*m-3 := by
  obtain ⟨_,_,_,h⟩ := presentation x
  obtain ⟨hr,ha⟩ := hx
  have := h.active_bound
  have := h.bound K
  omega

theorem rank_stratum_spectrum (h : Fits n b m) (j : ℕ) :
    (∃ x ∈ rankStratum n b m, count K x = j) ↔ j ≤ 3*b-2*m-3 ∧ Available K j := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨rank_stratum_bound K hx,count_available K _⟩
  intro hj
  obtain ⟨x,hx,he⟩ := (index_spectrum K h.witness j).mpr hj
  exact ⟨x,h.short hx,he⟩

theorem rank_stratum_dimension (h : Fits n b m) :
    affineDim (code '' rankStratum n b m) = natDim (3*b-2*m-3) :=
  dimension_of_available (rank_constructible n b m) (fun k ↦ rank_stratum_spectrum k h)

end FiniteHilbert.Segre.Kronecker
