import FiniteHilbert.KernelExtension
import FiniteHilbert.KernelRows

/-! Use regularity on the complement to match the products in the specified directions. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}

theorem match_mixed (B : Projection n 2) (ι : Vec r →ₗ[ℂ] Vec n)
    (π : Vec n →ₗ[ℂ] Vec r) (hY : ∀ i, β (Y i) = basisVector i)
    (hr : ∀ i, Regular (tensor H) (atSlope (t i))) :
    ∃ w : Vec n →ₗ[ℂ] Vec r, (∀ x, β x = 0 → w x = π x) ∧
      ∀ i u, atSlope (t i) (tensor B (Y i) (ι u)) =
        atSlope (t i) (tensor H (w (Y i)) u) := by
  choose v hv using fun i ↦ (hr i).2 ((member (tensor B) (atSlope (t i)) (Y i)).comp ι)
  obtain ⟨w,hw,he⟩ := extend_values hY π v
  refine ⟨w,hw,fun i u ↦ ?_⟩
  rw [he]
  exact (DFunLike.congr_fun (hv i) u).symm

theorem tensor_sub_pull (B : Projection n 2) (H : Projection r 2) (w : Vec n →ₗ[ℂ] Vec r)
    (x y : Vec n) :
    tensor (B - pull H w LinearMap.id) x y = tensor B x y - tensor H (w x) (w y) := by
  change tensor B x y - tensor (pull H w LinearMap.id) x y = _
  rw [tensor_pull,LinearMap.id_apply]

end FiniteHilbert.Segre.Compression
