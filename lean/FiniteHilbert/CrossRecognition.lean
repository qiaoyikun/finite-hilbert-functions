import FiniteHilbert.CrossMatrix
import FiniteHilbert.CrossBilinear
import FiniteHilbert.KernelRowMap
import FiniteHilbert.SingularBlockModel

/-! Recover the whole singular block from its products on the kernel and its lifts. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}

theorem adjusted_ray {v : Vec 2} {s c : ℂ} (h : atSlope s v = c * (s - d)) :
    v = (first v + c) • ray s - c • ray d := by
  have he : atSlope s (v + c • ray d) = 0 := by
    rw [map_add,h,map_smul,atSlope_ray,smul_eq_mul]
    ring
  rw [eq_sub_iff_add_eq]
  have hz : (v + c • ray d) 0 = first v + c := by
    change v 0 + c * 1 = v 0 + c
    rw [mul_one]
  exact (ray_of_zero he).trans (by rw [hz])

theorem cross_recognition (ht : Function.Injective t) (hd : ∀ i, d ≠ t i)
    (hY : ∀ i, β (Y i) = basisVector i)
    (hk : ∀ x y, β x = 0 → β y = 0 → tensor B x y = 0)
    (he : ∀ i x, β x = 0 → atSlope (t i) (tensor B (Y i) x) = g x * (t i-d)) :
    ∃ α γ, CrossBlock B t d α β γ ∧ ∀ x, β x = 0 → γ x = g x := by
  obtain ⟨a,c,hc⟩ := cross_matrix ht hd (fun i j ↦ tensor B (Y i) (Y j))
    (fun _ _ ↦ tensor_symm B _ _)
  let F := LinearMap.pi fun i ↦ member (tensor B) first (Y i) + g
  obtain ⟨α,hα,hα'⟩ := extend_values hY F a
  obtain ⟨γ,hγ,hγ'⟩ := extend_values hY g c
  let T := crossMap t d β α γ
  have eq : tensor B = T + T.flip := by
    have ht' (x y) : T x y = cross t d (β x) (α y) (γ y) := crossMap_apply ..
    have hz (x y) (hx : β x = 0) : T x y = 0 := by
      rw [ht',hx]
      simp [cross]
    apply symmetric_ext hY (tensor_symm B)
    · intro x y
      simp only [LinearMap.add_apply,LinearMap.flip_apply,add_comm]
    · intro x y hx hy
      change tensor B x y = T x y + T y x
      rw [hk x y hx hy,hz _ _ hx,hz _ _ hy,add_zero]
    · intro i x hx
      change tensor B (Y i) x = T (Y i) x + T x (Y i)
      rw [hz x _ hx,add_zero,ht',hY,cross_basis,hα x hx,hγ x hx]
      exact adjusted_ray (he i x hx)
    intro i j
    change tensor B (Y i) (Y j) = T (Y i) (Y j) + T (Y j) (Y i)
    rw [ht',ht',hY,hY,cross_basis,cross_basis,hα',hα',hγ',hγ']
    exact hc i j
  refine ⟨α,γ,fun x y ↦ ?_,hγ⟩
  rw [eq,LinearMap.add_apply,LinearMap.add_apply,LinearMap.flip_apply]
  exact congrArg₂ (· + ·) (crossMap_apply ..) (crossMap_apply ..)

end FiniteHilbert.Segre.Compression
