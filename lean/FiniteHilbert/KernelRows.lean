import FiniteHilbert.RegularAway
import FiniteHilbert.EvaluationVectors

/-! Row identities for a symmetric system whose determinant vanishes identically. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

theorem atSlope_apply (s : ℂ) (v : Vec 2) : atSlope s v = v 1 - s * v 0 := rfl

theorem ray_first (s : ℂ) : first (ray s) = 1 := rfl

theorem atSlope_ray (s r : ℂ) : atSlope s (ray r) = r - s := by
  change r - s * 1 = _
  rw [mul_one]

theorem ray_of_zero {v : Vec 2} (h : atSlope d v = 0) : v = v 0 • ray d := by
  rw [atSlope_apply,sub_eq_zero] at h
  funext i
  fin_cases i <;> simp [ray,h,mul_comm]

theorem ray_separate {a b u v : ℂ} (h : a ≠ b) (e : u • ray a = v • ray b) :
    u = 0 := by
  have he := congrArg (atSlope b) e
  rw [map_smul,map_smul,atSlope_ray,atSlope_ray,sub_self,smul_zero,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h)

structure Frame (B : Projection n 2) (t : Vec k) (d : ℂ) (ξ : Fin k → Vec n)
    (z : Vec n) (β : Vec n →ₗ[ℂ] Vec k) : Prop where
  distinct : Function.Injective t
  spare : ∀ i, d ≠ t i
  nonzero : z ≠ 0
  onto : Function.Surjective β
  row : ∀ i y, tensor B (ξ i) y = β y i • ray (t i)
  last : ∀ y, tensor B z y = (-(∑ i, β y i)) • ray d

end FiniteHilbert.Segre.Compression
