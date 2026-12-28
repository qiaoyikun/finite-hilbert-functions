import FiniteHilbert.ExactRankSpectrum

/-! Read finiteness and continuum cardinality from a complete parameter spectrum. -/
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

theorem finite_of_spectrum {D : HF} {S : Set (Classes D)} {d : ℕ} (hc : Moduli.Constructible S)
    (hs : ∀ (k : Subfield ℂ) (i : ℕ), (∃ x ∈ S, count k x = i) ↔ i ≤ d ∧ Available k i) :
    S.Finite ↔ d = 0 := by
  obtain ⟨k,hk,h⟩ := hc.countable_base
  rw [h.finite_iff hc]
  constructor
  · intro h0
    by_contra hd
    obtain ⟨x,hx,he⟩ := (hs k 1).mpr ⟨Nat.pos_of_ne_zero hd,available_countable _ _⟩
    exact zero_ne_one ((h0 _ hx).symm.trans he)
  intro hd x hx
  exact Nat.eq_zero_of_le_zero (((hs k _).mp ⟨x,hx,rfl⟩).1.trans_eq hd)

theorem rank_stratum_finite (h : Fits n b m) :
    (rankStratum n b m).Finite ↔ 3*b-2*m ≤ 3 := by
  rw [finite_of_spectrum (rank_constructible n b m) (fun k ↦ rank_stratum_spectrum k h)]
  omega

theorem rank_stratum_continuum (h : Fits n b m) (hr : 4 ≤ 3*b-2*m) :
    Nonempty (↥(rankStratum n b m) ≃ ℂ) :=
  (rank_constructible n b m).continuum fun hf ↦
    (show 3 < 3*b-2*m from hr).not_ge ((rank_stratum_finite h).mp hf)

end FiniteHilbert.Segre.Kronecker
