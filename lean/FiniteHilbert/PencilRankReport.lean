import FiniteHilbert.RankFiniteness

/-! Give the exact semantics of a rank query, including the continuum case. -/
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

inductive RankReport where
  | empty
  | finite (classes : ℕ)
  | continuum (dimension : ℕ)
  deriving DecidableEq, Repr

def RankReport.Spec {D : HF} (C : Set (Classes D)) : RankReport → Prop
  | .empty => C = ∅
  | .finite w => C.Nonempty ∧ C.Finite ∧ C.ncard = w ∧ affineDim (code '' C) = natDim 0
  | .continuum t => Nonempty (↥C ≃ ℂ) ∧ 0 < t ∧ affineDim (code '' C) = natDim t ∧
      ∀ (K : Subfield ℂ) (j : ℕ), (∃ x ∈ C, count K x = j) ↔ j ≤ t ∧ Available K j

def rankReport (r w : ℕ) : RankReport :=
  if r ≤ 3 then .finite w else .continuum (r-3)

theorem report_correct {D : HF} {C : Set (Classes D)} {w : ℕ}
    (hc : Moduli.Constructible C)
    (hs : ∀ (K : Subfield ℂ) (j : ℕ), (∃ x ∈ C, count K x = j) ↔
      j ≤ r-3 ∧ Available K j) (hw : r ≤ 3 → C.ncard = w) :
    RankReport.Spec C (rankReport r w) := by
  have hd := dimension_of_available hc hs
  have hf := finite_of_spectrum hc hs
  rw [rankReport]
  split
  · rename_i hr
    obtain ⟨x,hx,_⟩ := (hs ⊥ 0).mpr ⟨Nat.zero_le _,available_zero _⟩
    refine ⟨⟨x,hx⟩,hf.mpr (by omega),hw hr,?_⟩
    rwa [show r-3 = 0 by omega] at hd
  rename_i hr
  exact ⟨hc.continuum (fun h ↦ hr (by have := hf.mp h; omega)),by omega,hd,hs⟩

end FiniteHilbert.Segre.Kronecker
