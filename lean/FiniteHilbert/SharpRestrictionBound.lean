import FiniteHilbert.ResidualRootCount
import FiniteHilbert.PullbackResidualFactor
import FiniteHilbert.ResidualRootInclusion
import FiniteHilbert.LimitCompressionBound

/-! Apply the sharp support estimate to all representatives of the orbit. -/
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

theorem Presents.sharp_support (hx : Presents L H x) (hs : SymSq.Fixed.Has H D)
    (hm : m + L.length = n) : x ∈ supportIdeal n m (L.sum + (rootsOf D).card) := by
  intro A ha f h N hr
  obtain ⟨R,hd,he⟩ := hx.realize ha
  have hsize := hd.size_eq
  rw [cost_eq] at hsize
  have hm' : m = r+2*L.sum := by omega
  obtain ⟨I,q,hi,hf⟩ := pullback_factor hd f
  have hk := (hf.full h hm' hi).1
  obtain ⟨T,ht⟩ := Segre.record (op hk)
  have hT : SymSq.Fixed.Has R T := ⟨hk,ht⟩
  obtain ⟨hi',hb⟩ := hf.support (N := N) ⟨h,hr⟩ hT hm' hi
  rw [he.root_count hs hT,← Finset.card_sdiff_add_card_eq_card hi']
  exact Nat.add_le_add_right hb _

end FiniteHilbert.Segre.Kronecker
