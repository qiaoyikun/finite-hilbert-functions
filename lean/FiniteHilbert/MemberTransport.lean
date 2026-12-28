import FiniteHilbert.KroneckerCorank

/-! Transport kernels and their dimensions across an input equivalence. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}

theorem subspace_dim (e : U ≃ₗ[ℂ] V) {S : Submodule ℂ U} {T : Submodule ℂ V}
    (he : ∀ x, x ∈ S ↔ e x ∈ T) : finrank ℂ S = finrank ℂ T := by
  refine (e.ofSubmodules S T ?_).finrank_eq
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (he x).mp hx
  intro hy
  exact ⟨e.symm y,(he _).mpr (by rwa [e.apply_symm_apply]),e.apply_symm_apply y⟩

theorem member_zero (x : U) :
    member F l x = 0 ↔ ∀ y, l (F x y) = 0 :=
  ⟨fun h y ↦ DFunLike.congr_fun h y,fun h ↦ LinearMap.ext h⟩

theorem kernel_iff {e : U ≃ₗ[ℂ] V} (he : ∀ x y, F x y = G (e x) (e y))
    (l : Dual ℂ (Vec 2)) (x : U) :
    member F l x = 0 ↔ member G l (e x) = 0 := by
  rw [member_zero,member_zero]
  simp only [he]
  constructor
  · intro h y
    obtain ⟨z,rfl⟩ := e.surjective y
    exact h z
  exact fun h y ↦ h (e y)

theorem Congruent.nullity_eq (h : Congruent F G) (l : Dual ℂ (Vec 2)) :
    nullity F l = nullity G l := by
  obtain ⟨e,he⟩ := h
  exact subspace_dim e (S := LinearMap.ker (member F l))
    (T := LinearMap.ker (member G l)) (kernel_iff he l)

end FiniteHilbert.Segre.Kronecker
