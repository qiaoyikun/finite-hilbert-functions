import FiniteHilbert.FrameRowRange

/-! Lift residual kernel vectors by subtracting a suitable selected row. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}

theorem Frame.lift_kernel (h : Frame B t d ξ z β) (hp : Complement (rowMap ξ z) β P ι π)
    {s : ℂ} {u : Vec r}
    (hu : member (tensor (pull B ι LinearMap.id)) (atSlope s) u = 0) :
    ∃ y, β y = 0 ∧ π y = u ∧ member (tensor B) (atSlope s) y = 0 := by
  have hk (x) (hx : β x = 0) : member (tensor B) (atSlope s) (ι u) x = 0 := by
    change atSlope s (tensor B (ι u) x) = 0
    rw [h.kernel_pair hp _ _ (hp.inside _) hx,hp.section_eq]
    exact DFunLike.congr_fun hu (π x)
  obtain ⟨a,ha⟩ := h.range_row s hk
  refine ⟨ι u - rowMap ξ z a,?_,?_,?_⟩
  · rw [map_sub,hp.inside,h.kills,sub_self]
  · rw [map_sub,hp.section_eq,hp.kill,sub_zero]
  rw [map_sub,ha,sub_self]

end FiniteHilbert.Segre.Compression
