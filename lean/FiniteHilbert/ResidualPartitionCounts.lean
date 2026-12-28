import FiniteHilbert.UniformIndexCount

/-! Determine the full spectrum and the restricted partition formula at fixed rank and residual size. -/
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

theorem residual_constructible (n b r : ℕ) :
    Moduli.Constructible (residualStratum n b r) :=
  Moduli.constructible_locallyClosed (residual_locallyClosed n b r)

theorem residual_bound (hx : x ∈ residualStratum n b r) : count K x ≤ r-3 := by
  obtain ⟨L,s,R,h⟩ := presentation x
  have he : s = r := h.residual.symm.trans hx.2
  exact he ▸ h.bound K

theorem Compatible.spectrum (h : Compatible n b r d) (j : ℕ) :
    (∃ x ∈ residualStratum n b r, count K x = j) ↔ j ≤ r-3 ∧ Available K j := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨residual_bound K hx,count_available K _⟩
  intro hj
  obtain ⟨L,hl⟩ := h.parts
  obtain ⟨x,hx,he⟩ := (index_spectrum K (h.realize hl) j).mpr hj
  exact ⟨x,h.subset hl hx,he⟩

theorem Compatible.dimension (h : Compatible n b r d) :
    affineDim (code '' residualStratum n b r) = natDim (r-3) :=
  dimension_of_available (residual_constructible n b r) (fun k ↦ h.spectrum k)

theorem Compatible.finite (h : Compatible n b r d) :
    (residualStratum n b r).Finite ↔ r ≤ 3 := by
  rw [finite_of_spectrum (residual_constructible n b r) (fun k ↦ h.spectrum k)]
  omega

theorem Compatible.continuum (h : Compatible n b r d) (hr : 4 ≤ r) :
    Nonempty (↥(residualStratum n b r) ≃ ℂ) :=
  (residual_constructible _ _ _).continuum fun hf ↦
    (show 3 < r from hr).not_ge (h.finite.mp hf)

theorem Compatible.card (h : Compatible n b r d) (hr : r ≤ 3) :
    (residualStratum n b r).ncard = (indexPartitions (n-b) d).card *
      (regularNumber r + if 0 < d then 1 else 0) := by
  rw [h.union]
  exact h.count_selected hr _ (Finset.Subset.refl _)

end FiniteHilbert.Segre.Kronecker
