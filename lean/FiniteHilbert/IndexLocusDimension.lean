import FiniteHilbert.KroneckerIndexSet
import FiniteHilbert.FullResidualSpectrum

/-! Decide which lists occur and compute the sharp dimension of their loci. -/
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

theorem regular_size (hu : u ∉ SingularPencil.locus r) : 2 ≤ r := by
  obtain ⟨_,h⟩ := (Segre.regular_iff _).mp hu
  exact (Collision.admissible_size h.properties.1).trans h.properties.2.le

theorem index_nonempty :
    (indexSet n L r).Nonempty ↔ n = r + blockSize L ∧ (2 ≤ r ∨ ∃ k ∈ L, 0 < k) := by
  constructor
  · rintro ⟨x,H,h⟩
    refine ⟨h.size,?_⟩
    rcases h.output with hk | hs
    · exact .inr hk
    obtain ⟨u,hu⟩ := h.extends_iff.mpr hs
    exact .inl (regular_size hu.regular)
  rintro ⟨hd,hr|hk⟩
  · obtain ⟨x,⟨u,_,_,_,h⟩,_⟩ := (extended_regular_spectrum ⊥ hd hr 0).mpr
      ⟨Nat.zero_le _,available_zero _⟩
    exact ⟨x,_,h⟩
  obtain ⟨x,H,h,_⟩ := dependent_nonempty.mpr ⟨hd,hk⟩
  exact ⟨x,H,h⟩

theorem index_spectrum (hn : (indexSet n L r).Nonempty) (j : ℕ) :
    (∃ x ∈ indexSet n L r, count K x = j) ↔ j ≤ r - 3 ∧ Available K j := by
  constructor
  · rintro ⟨x,⟨_,h⟩,rfl⟩
    exact ⟨h.bound K,count_available K _⟩
  intro hj
  by_cases hr : 2 ≤ r
  · rw [index_union]
    obtain ⟨x,hx,he⟩ := (extended_regular_spectrum K (index_nonempty.mp hn).1 hr j).mpr hj
    exact ⟨x,.inl hx,he⟩
  obtain ⟨x,H,h⟩ := hn
  have := h.bound K
  exact ⟨x,⟨H,h⟩,by omega⟩

theorem index_dimension (hn : (indexSet n L r).Nonempty) :
    affineDim (code '' indexSet n L r) = natDim (r-3) :=
  dimension_of_available (index_constructible (index_nonempty.mp hn).1)
    (fun k ↦ index_spectrum k hn)

end FiniteHilbert.Segre.Kronecker
