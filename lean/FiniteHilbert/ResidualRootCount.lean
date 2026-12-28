import FiniteHilbert.ResidualChart
import FiniteHilbert.RelabelDeterminant

/-! Projective equivalence preserves the number of determinant roots, including for dependent pairs. -/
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

theorem Equivalent.root_count (he : Equivalent (tensor H) (tensor R))
    (hh : SymSq.Fixed.Has H N) (hk : SymSq.Fixed.Has R D) :
    (rootsOf N).card = (rootsOf D).card := by
  obtain ⟨h,hr⟩ := hh
  obtain ⟨k,hs⟩ := hk
  have hm := (hr.projective_iff hs).mp
    ((RegularPencil.classification h k (tensor_symm H) (tensor_symm R)).mp he)
  obtain ⟨u,hu⟩ := roots_exist (n := r) (L := N) (hr.dim.trans (by simp [Vec]))
  obtain ⟨v,hv,hv'⟩ := hu.transform hm
  rw [Determinants.root_support hr.pos hu,Determinants.root_support hs.pos hv']
  exact (BinaryForms.images.distinct_eq hv).symm

end FiniteHilbert.Segre.Kronecker
