import FiniteHilbert.RepresentativeDecomposition

/-! Find a regular chart while preserving the class and its list of singular indices. -/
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

theorem Presents.in_chart (hx : Presents L H x) :
    ∃ (R : Projection r 2) (D : Blocks ℂ), Presents L R x ∧ SymSq.Fixed.Has R D := by
  obtain ⟨R,he,h⟩ := pair_chart hx.regular
  obtain ⟨D,hd⟩ := Segre.record (op h)
  have ho := (presents_iff.mp (Exists.intro x hx)).2.2
  obtain ⟨z,hz⟩ := (presents_iff (n := n) (L := L) (H := R)).mpr
    ⟨hx.size,he.regular hx.regular,ho.imp_right he.independent⟩
  exact ⟨R,D,((hx.eq_iff hz).mpr ⟨.refl _,he⟩).symm ▸ hz,h,hd⟩

end FiniteHilbert.Segre.Kronecker
