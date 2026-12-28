import FiniteHilbert.KernelExtension

/-! It suffices to verify a symmetric bilinear identity on the three component products. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {E : Type*} [AddCommGroup E] [Module ℂ E]

def crossMap (t : Vec k) (d : ℂ) (β α : Vec n →ₗ[ℂ] Vec k) (γ : Dual ℂ (Vec n)) :
    Vec n →ₗ[ℂ] Vec n →ₗ[ℂ] Vec 2 :=
  (combine fun i ↦ ((LinearMap.proj i).comp α).smulRight (ray (t i)) -
    γ.smulRight (ray d)).comp β

theorem crossMap_apply (t : Vec k) (d : ℂ) (β α : Vec n →ₗ[ℂ] Vec k) (γ : Dual ℂ (Vec n))
    (x y : Vec n) : crossMap t d β α γ x y = cross t d (β x) (α y) (γ y) := by
  simp only [crossMap,LinearMap.comp_apply,combine,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,cross]

theorem symmetric_ext (hY : ∀ i, β (Y i) = basisVector i)
    {F G : Vec n →ₗ[ℂ] Vec n →ₗ[ℂ] E}
    (hf : ∀ x y, F x y = F y x) (hg : ∀ x y, G x y = G y x)
    (hk : ∀ x y, β x = 0 → β y = 0 → F x y = G x y)
    (hb : ∀ i x, β x = 0 → F (Y i) x = G (Y i) x)
    (hc : ∀ i j, F (Y i) (Y j) = G (Y i) (Y j)) : F = G := by
  refine lift_ext hY (fun x hx ↦ lift_ext hY (fun y hy ↦ hk x y hx hy) ?_)
    (fun i ↦ lift_ext hY (hb i) (hc i))
  intro i
  rw [hf,hg,hb i x hx]

end FiniteHilbert.Segre.Compression
