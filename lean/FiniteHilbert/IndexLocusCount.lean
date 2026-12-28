import FiniteHilbert.IndexLocusDimension

/-! Compute the contribution of a fixed singular list to the class count. -/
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

theorem index_finite (hd : n = r + blockSize L) :
    (indexSet n L r).Finite ↔ r ≤ 3 := by
  have hc := index_constructible hd
  obtain ⟨k,hk,h⟩ := hc.countable_base
  rw [h.finite_iff hc]
  constructor
  · intro h0
    by_contra! hr
    have hn := index_nonempty.mpr ⟨hd,.inl (by omega)⟩
    obtain ⟨x,hx,h1⟩ := (index_spectrum k hn 1).mpr ⟨by omega,available_countable _ _⟩
    exact zero_ne_one ((h0 _ hx).symm.trans h1)
  rintro hr x ⟨H,hx⟩
  have := hx.bound k
  omega

theorem index_continuum (hd : n = r + blockSize L) (hr : 4 ≤ r) :
    Nonempty (↥(indexSet n L r) ≃ ℂ) :=
  (index_constructible hd).continuum fun h ↦ (show 3 < r from hr).not_ge ((index_finite hd).mp h)

theorem extend_card (hd : n = r + blockSize L) (hr : S ⊆ (SingularPencil.locus r)ᶜ) :
    (extendSet n L S).ncard = S.ncard := by
  obtain ⟨e,_⟩ := extend_equiv hd hr
  rw [← Set.Nat.card_coe_set_eq,← Set.Nat.card_coe_set_eq]
  exact Nat.card_congr e.symm

theorem index_card (hd : n = r + blockSize L) (hr : r ≤ 3) :
    (indexSet n L r).ncard = ((SingularPencil.locus r)ᶜ).ncard +
      if ∃ k ∈ L, 0 < k then 1 else 0 := by
  have h := (index_finite hd).mpr hr
  rw [index_union] at h ⊢
  rw [Set.ncard_union_eq (index_disjoint n L r) (Set.finite_union.mp h).1
    (dependent_unique n L r).finite,dependent_count hd,extend_card hd (Set.Subset.refl _)]

end FiniteHilbert.Segre.Kronecker
