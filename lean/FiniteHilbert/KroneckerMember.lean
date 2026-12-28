import FiniteHilbert.KroneckerSum

/-! The rectangular part has full rank at every projective member. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}

theorem functional_chart (hl : l ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ (l = a • first ∨ ∃ s, l = a • atSlope s) := by
  let a := l (basisVector 0)
  let b := l (basisVector 1)
  have he (x) : l x = a * x 0 + b * x 1 :=
    (apply_basis l x).trans (Fin.sum_univ_two _)
  by_cases hb : b = 0
  · have eq : l = a • first := by
      refine LinearMap.ext fun x ↦ ?_
      rw [he,hb,zero_mul,add_zero]
      rfl
    exact ⟨a,fun h ↦ hl (by rw [eq,h,zero_smul]),.inl eq⟩
  refine ⟨b,hb,.inr ⟨-a/b,LinearMap.ext fun x ↦ ?_⟩⟩
  rw [he,LinearMap.smul_apply,atSlope_apply,smul_eq_mul]
  field_simp
  ring

def leg (k : ℕ) (l : Dual ℂ (Vec 2)) : (Vec k × ℂ) →ₗ[ℂ] Vec k :=
  LinearMap.pi fun i ↦
    (l (ray (nodes k i))) • ((LinearMap.proj i).comp (LinearMap.fst ℂ _ _)) -
    (l (ray k)) • (LinearMap.snd ℂ _ _)

theorem leg_apply (p : Vec k × ℂ) (i : Fin k) :
    leg k l p i = p.1 i * l (ray (nodes k i)) - p.2 * l (ray k) := by
  rw [mul_comm,mul_comm p.2]
  rfl

theorem leg_onto (k : ℕ) (hl : l ≠ 0) : Function.Surjective (leg k l) := by
  intro v
  obtain ⟨a,ha,h | ⟨s,h⟩⟩ := functional_chart hl
  · refine ⟨((fun i ↦ v i / a),0),funext fun i ↦ ?_⟩
    rw [leg_apply,h]
    simp only [LinearMap.smul_apply,smul_eq_mul,ray_first,mul_one,zero_mul,sub_zero,
      div_mul_cancel₀ _ ha]
  obtain ⟨p,hp⟩ := solve_cross (nodes_injective k) nodes_spare s (fun i ↦ v i / a)
  refine ⟨p,funext fun i ↦ ?_⟩
  rw [leg_apply,h,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    atSlope_ray,atSlope_ray,← div_mul_cancel₀ (v i) ha,← hp i]
  ring

end FiniteHilbert.Segre.Kronecker
