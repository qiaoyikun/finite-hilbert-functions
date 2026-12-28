import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Measure the dimension cost of an orthogonal pair against one injective restriction. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Kronecker

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
variable {v : U} {B : U →ₗ[ℂ] Dual ℂ U}
variable {I J : Submodule ℂ U}

theorem orthogonal_dimension (ho : ∀ x ∈ I, ∀ y ∈ J, B x y = 0)
    (hi : Function.Injective (B.domRestrict I)) :
    finrank ℂ I + finrank ℂ J ≤ finrank ℂ U := by
  have he : ∀ x, B.domRestrict I x ∈ J.dualAnnihilator :=
    fun x ↦ (Submodule.mem_dualAnnihilator _).mpr (ho _ x.property)
  let f := (B.domRestrict I).codRestrict _ he
  have hf : Function.Injective f := fun _ _ h ↦ hi (congrArg Subtype.val h)
  have := finrank_le_finrank_of_injective hf
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq J
  omega

theorem orthogonal_radical_bound (hs : ∀ x y, B x y = B y x)
    (ho : ∀ x ∈ I, ∀ y ∈ J, B x y = 0) (hi : Function.Injective (B.domRestrict I)) :
    finrank ℂ I + finrank ℂ (J ⊔ ker B : Submodule ℂ U) ≤ finrank ℂ U := by
  refine orthogonal_dimension ?_ hi
  intro x hx
  have hh : J ⊔ ker B ≤ ker (B x) := by
    refine sup_le (fun y hy ↦ ho x hx y hy) ?_
    intro y hy
    rw [LinearMap.mem_ker,hs,show B y = 0 from hy,LinearMap.zero_apply]
  exact fun y hy ↦ hh hy

end FiniteHilbert.Segre.Kronecker
