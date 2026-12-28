import FiniteHilbert.ResidualCountBound

/-! Realize the entire interval using simple regular residuals. -/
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

theorem stratum_regular (r s : ℕ) : stratum r s ⊆ (SingularPencil.locus r)ᶜ := by
  rintro u ⟨D,hu,_⟩
  exact hu.regular

theorem regular_spectrum (hr : 2 ≤ r) (j : ℕ) :
    (∃ u ∈ (SingularPencil.locus r)ᶜ, count K u = j) ↔ j ≤ r - 3 ∧ Available K j := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨regular_count K hu,count_available K _⟩
  intro hj
  obtain ⟨u,hu,he⟩ := (stratum_spectrum hr (by omega : 0 < r) le_rfl K j).mpr hj
  exact ⟨u,stratum_regular _ _ hu,he⟩

theorem full_residual_spectrum (hd : n = r + blockSize L) (hr : 2 ≤ r) (j : ℕ) :
    (∃ x ∈ extendSet n L (stratum r r), count K x = j) ↔
      j ≤ r - 3 ∧ Available K j :=
  (extend_spectrum K hd (stratum_regular r r) j).trans
    (stratum_spectrum hr (by omega) le_rfl K j)

theorem extended_regular_spectrum (hd : n = r + blockSize L) (hr : 2 ≤ r) (j : ℕ) :
    (∃ x ∈ extendSet n L (SingularPencil.locus r)ᶜ, count K x = j) ↔
      j ≤ r - 3 ∧ Available K j :=
  (extend_spectrum K hd (Set.Subset.refl _) j).trans (regular_spectrum K hr j)

end FiniteHilbert.Segre.Kronecker
