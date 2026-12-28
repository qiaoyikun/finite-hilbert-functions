import FiniteHilbert.KroneckerSum

/-! Control the codimension of an inverse image by the quotient map. -/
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
variable {H' : Projection r 2}
variable {P : List ℕ}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    {q : U →ₗ[ℂ] V} {Y : Submodule ℂ V}

theorem comap_bound (q : U →ₗ[ℂ] V) (Y : Submodule ℂ V) :
    finrank ℂ U + finrank ℂ Y ≤ finrank ℂ (Y.comap q) + finrank ℂ V := by
  let f := Y.mkQ.comp q
  have hk : ker f = Y.comap q := Submodule.ext fun _ ↦ Submodule.Quotient.mk_eq_zero Y
  have hd := f.finrank_range_add_finrank_ker
  rw [hk] at hd
  have := (LinearMap.range f).finrank_le
  have := Y.finrank_quotient_add_finrank
  omega

theorem comap_exact (hq : Function.Surjective q) (Y : Submodule ℂ V) :
    finrank ℂ U + finrank ℂ Y = finrank ℂ (Y.comap q) + finrank ℂ V := by
  let f := Y.mkQ.comp q
  have hk : ker f = Y.comap q := Submodule.ext fun _ ↦ Submodule.Quotient.mk_eq_zero Y
  have hs : Function.Surjective f := Y.mkQ_surjective.comp hq
  have hd := f.finrank_range_add_finrank_ker
  rw [hk,range_eq_top.mpr hs,finrank_top] at hd
  have := Y.finrank_quotient_add_finrank
  omega

end FiniteHilbert.Segre.Kronecker
