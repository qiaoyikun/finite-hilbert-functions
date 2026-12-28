import FiniteHilbert.SharpRestrictionBound
import FiniteHilbert.WitnessCompression

/-! The maximum number of distinct roots is attained on a single restriction. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}
variable {q : I →ₗ[ℂ] Vec r} {D : Blocks ℂ} {d : ℕ}
variable {R : Projection r 2} {x y : Classes [1,n,2]} {M : List ℕ}

theorem Presents.support_iff (hx : Presents L H x) (hs : SymSq.Fixed.Has H D)
    (hm : m + L.length = n) :
    x ∈ supportIdeal n m k ↔ L.sum + (rootsOf D).card ≤ k := by
  constructor
  · intro hb
    obtain ⟨A,ha,hd⟩ := hx
    obtain ⟨g,N,⟨h,hr⟩,hl⟩ := witness_compression hd hs hm
    exact hl.trans (hb A ha g h hr)
  intro hb A ha f h N hr
  exact (hx.sharp_support hs hm A ha f h hr).trans hb

theorem exact_compression_support (ha : Compression.Decomposition A L H)
    (hs : SymSq.Fixed.Has H D) (hm : m + L.length = n) :
    ∃ (g : Vec m →ₗ[ℂ] Vec n) (N : Blocks ℂ),
      SymSq.Fixed.Has (pull A g LinearMap.id) N ∧
      rootsOf D ⊆ rootsOf N ∧ (rootsOf N \ rootsOf D).card = L.sum := by
  obtain ⟨g,N,h,hl⟩ := witness_compression ha hs hm
  obtain ⟨I,q,hi,hf⟩ := pullback_factor ha g
  have hsize := ha.size_eq
  rw [cost_eq] at hsize
  obtain ⟨ht,hb⟩ := hf.support h hs (d := L.sum) (by omega) hi
  exact ⟨g,N,h,ht,hb.antisymm (Nat.le_of_add_le_add_right
    (hl.trans (Finset.card_sdiff_add_card_eq_card ht).ge))⟩

end FiniteHilbert.Segre.Kronecker
