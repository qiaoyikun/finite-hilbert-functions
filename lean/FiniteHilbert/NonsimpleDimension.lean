import FiniteHilbert.AllPencilSpectrum
import FiniteHilbert.RegularFullSupport

/-! Measure the complement of the simple stratum including all singular classes. -/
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

theorem nonsimple_constructible (n : ℕ) :
    Moduli.Constructible (stratum n n)ᶜ := by
  rw [← code_constructible_iff,Set.image_compl_eq_range_diff_image code_injective]
  exact (code_range _).diff (code_constructible_iff.mpr (stratum_constructible _ _))

theorem stratum_card {a b : ℕ} (h : x ∈ stratum n a) (g : x ∈ stratum n b) : a = b := by
  obtain ⟨D,hd,rfl⟩ := h
  obtain ⟨E,he,rfl⟩ := g
  exact le_antisymm (Collision.support_le he hd le_rfl) (Collision.support_le hd he le_rfl)

theorem nonsimple_spectrum (hn : 2 ≤ n) (j : ℕ) :
    (∃ x ∈ (stratum n n)ᶜ, count K x = j) ↔ j ≤ n - 4 ∧ Available K j := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨nonsimple_bound K hx,count_available K _⟩
  rintro ⟨hj,hk⟩
  obtain ⟨x,hx,he⟩ := (stratum_spectrum hn (by omega : 0 < n-1) (by omega) K j).mpr
    ⟨by omega,hk⟩
  exact ⟨x,fun h ↦ (show n-1 ≠ n by omega) (stratum_card hx h),he⟩

theorem nonsimple_dimension (hn : 2 ≤ n) :
    affineDim (code '' (stratum n n)ᶜ) = natDim (n-4) :=
  dimension_of_available (nonsimple_constructible n) (fun k ↦ nonsimple_spectrum k hn)

end FiniteHilbert.Segre.Kronecker
