import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A hyperplane perpendicular to an isotropic vector has a nonsingular slice. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Kronecker

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
variable {v : U} {B : U →ₗ[ℂ] Dual ℂ U}

theorem regular_slice (hs : ∀ x y, B x y = B y x) (hi : Function.Injective B)
    (hv : v ≠ 0) (h : B v v = 0) :
    ∃ g : Dual ℂ (ker (B v)), g ⟨v,h⟩ = 1 ∧
      ∀ x : ker (B v), g x = 0 →
        (∀ y : ker (B v), g y = 0 → B x.val y.val = 0) → x = 0 := by
  have hn : B v ≠ 0 := fun e ↦ hv (hi (e.trans (map_zero B).symm))
  obtain ⟨u,hu⟩ := (range_eq_top.mp (Dual.range_eq_top_of_ne_zero hn)) 1
  let Y := ker (B v)
  let g := (B u).domRestrict Y
  let w : Y := ⟨v,h⟩
  have hg : g w = 1 := (hs u v).trans hu
  refine ⟨g,hg,?_⟩
  intro x hx he
  have hz (y : Y) : B x.val y.val = 0 := by
    have hy := he (y - g y • w) (by rw [map_sub,map_smul,hg,smul_eq_mul,mul_one,sub_self])
    change B x.val (y.val - g y • v) = 0 at hy
    simpa only [map_sub,map_smul,hs x.val v,show B v x.val = 0 from x.property,
      smul_zero,sub_zero] using hy
  apply Subtype.ext
  apply hi
  apply LinearMap.ext
  intro z
  have ht := hz ⟨z - B v z • u,show B v (z - B v z • u) = 0 by simp [hu]⟩
  change B x.val (z - B v z • u) = 0 at ht
  change B u x.val = 0 at hx
  change B x.val z = B 0 z
  simpa only [map_zero,LinearMap.zero_apply,map_sub,map_smul,hs x.val u,hx,
    smul_zero,sub_zero] using ht

end FiniteHilbert.Segre.Kronecker
