import FiniteHilbert.NormalRankSpectrum

/-! Thresholds, spectra, and dimensions for all closed rank ideals. -/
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

theorem ideal_nonempty : (rankIdeal n b).Nonempty ↔ 2 ≤ min n b := by
  constructor
  · rintro ⟨x,hx⟩
    exact (rank_min x).trans (le_min ((normal_active x).trans (active_le x)) hx)
  intro h
  obtain ⟨x,hx⟩ := exact_nonempty.mpr ⟨h,min_le_left n b⟩
  exact ⟨x,le_trans (le_of_eq hx) (min_le_right _ _)⟩

theorem ideal_spectrum (h : 2 ≤ min n b) (j : ℕ) :
    (∃ x ∈ rankIdeal n b, count K x = j) ↔ j ≤ min n b-3 ∧ Available K j :=
  between_spectrum K h (min_le_left n b) (fun _ hx ↦ hx.1.le.trans (min_le_right _ _))
    (fun x hx ↦ le_min ((normal_active x).trans (active_le x)) hx) j

theorem ideal_constructible (n b : ℕ) : Moduli.Constructible (rankIdeal n b) :=
  Moduli.constructible_closed (normal_closed n 2 b)

theorem ideal_dimension (h : 2 ≤ min n b) :
    affineDim (code '' rankIdeal n b) = natDim (min n b-3) :=
  dimension_of_available (ideal_constructible _ _) (fun k ↦ ideal_spectrum k h)

theorem ideal_finite : (rankIdeal n b).Finite ↔ min n b ≤ 3 := by
  by_cases h : 2 ≤ min n b
  · rw [finite_of_spectrum (ideal_constructible _ _) (fun k ↦ ideal_spectrum k h)]
    omega
  rw [Set.not_nonempty_iff_eq_empty.mp (mt ideal_nonempty.mp h)]
  exact iff_of_true Set.finite_empty (by omega)

theorem ideal_continuum (h : 4 ≤ min n b) :
    Nonempty (↥(rankIdeal n b) ≃ ℂ) :=
  (ideal_constructible _ _).continuum (fun hf ↦ (show 3 < min n b from h).not_ge
    (ideal_finite.mp hf))

end FiniteHilbert.Segre.Kronecker
