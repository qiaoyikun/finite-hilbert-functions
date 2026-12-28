import FiniteHilbert.CompressionSupportIdeal
import FiniteHilbert.RankSizeSupport
import FiniteHilbert.RepresentativeDecomposition

/-! Pass the index bound to every specialization in the unmarked algebra quotient. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}
variable {x y : Classes [1,n,2]}

theorem Presents.support (hx : Presents L H x) (hm : m + L.length = n) :
    x ∈ supportIdeal n m (m-L.sum) := by
  intro A ha f h N hr
  obtain ⟨_,hd,_⟩ := hx.realize ha
  exact Nat.le_sub_of_add_le (compression_support hd hm h hr)

theorem support_obstruction (hx : Presents L H x) (hm : m + L.length = n)
    (hn : 2 ≤ m) (hle : y ≤ x) (hz : law Z ∈ orbit y)
    (h : Regular (tensor (pull Z f LinearMap.id)) first)
    (hr : Records (op h) N) : (rootsOf N).card + L.sum ≤ m := by
  have hb := support_lower hn (hx.support hm) hle Z hz f h hr
  have hd := hx.size
  rw [cost_eq] at hd
  omega

end FiniteHilbert.Segre.Kronecker
