import FiniteHilbert.ExtensionGraph

/-! Compare the two code dimensions using a common field of invariance. -/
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

theorem Extends.twist (h : Extends L u x) (σ : ℂ ≃+* ℂ) :
    Extends L (twistOrder σ _ u) (twistOrder σ _ x) := by
  obtain ⟨H,hu,h⟩ := h
  exact ⟨_,twistProjection_mem σ hu,h.twist σ⟩

theorem extend_fixed {k : Subfield ℂ} {B : Set ℂ} (hs : FixedFamily k B S)
    (n : ℕ) (L : List ℕ) : FixedFamily k B (extendSet n L S) := by
  rintro σ hσ x ⟨u,hu,h⟩
  exact ⟨_,hs σ hσ u hu,h.twist σ⟩

theorem extend_dimension (hd : n = r + blockSize L) (hr : S ⊆ (SingularPencil.locus r)ᶜ)
    (hs : Moduli.Constructible S) :
    affineDim (code '' extendSet n L S) = affineDim (code '' S) := by
  obtain ⟨k,hk,h⟩ := hs.countable_base
  have he (j : ℕ) : natDim j ≤ affineDim (code '' extendSet n L S) ↔
      natDim j ≤ affineDim (code '' S) := by
    rw [(extend_fixed h n L).code_dimension (extend_constructible hd hs),
      h.code_dimension hs,extend_spectrum k hd hr]
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hz : extendSet n L S = ∅ := by simp [extendSet,hS]
    rw [hz,hS,Set.image_empty,Set.image_empty,affineDim_empty,affineDim_empty]
  obtain ⟨j,hj⟩ := Fibers.affine_nat (hS.image code)
  have ha := (he j).mpr hj.ge
  obtain ⟨i,hi⟩ := Fibers.affine_nat (Fibers.nonempty_of_dim ha)
  exact le_antisymm (hi.trans_le ((he i).mp hi.ge)) (hj.trans_le ha)

end FiniteHilbert.Segre.Kronecker
