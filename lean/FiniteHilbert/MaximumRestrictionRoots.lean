import FiniteHilbert.AttainedRestrictionBound
import FiniteHilbert.PresentedResidualChart
import FiniteHilbert.PencilNormalRank

/-! The maximum root count of a restriction of normal-rank size as a function on algebra classes. -/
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

def maxRoots (x : Classes [1,n,2]) : ℕ :=
  sInf {k | x ∈ supportIdeal n (normalRank x) k}

theorem Presents.max_roots (hx : Presents L H x) (hs : SymSq.Fixed.Has H D) :
    maxRoots x = L.sum + (rootsOf D).card := by
  have he : {k | x ∈ supportIdeal n (normalRank x) k} =
      Set.Ici (L.sum + (rootsOf D).card) :=
    Set.ext fun _ ↦ hx.support_iff hs hx.normal
  rw [maxRoots,he,csInf_Ici]

theorem max_roots_le (x : Classes [1,n,2]) (k : ℕ) :
    maxRoots x ≤ k ↔ x ∈ supportIdeal n (normalRank x) k := by
  obtain ⟨L,r,H,h⟩ := Kronecker.presentation x
  obtain ⟨R,D,hx,hs⟩ := h.in_chart
  rw [hx.max_roots hs,hx.support_iff hs hx.normal]

end FiniteHilbert.Segre.Kronecker
