import FiniteHilbert.KernelResidual
import FiniteHilbert.CrossRecognition

/-! Split off one singular block under finitely many regularity conditions. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}

theorem Frame.split (h : Frame B t d ξ z β) (hp : Complement (rowMap ξ z) β P ι π)
    (hr : ∀ i, Regular (tensor (pull B ι LinearMap.id)) (atSlope (t i))) :
    ∃ (w : Vec n →ₗ[ℂ] Vec r), ∃ α γ,
      CrossBlock (B - pull (pull B ι LinearMap.id) w LinearMap.id) t d α β γ := by
  choose Y hY using fun i ↦ h.onto (basisVector i)
  obtain ⟨w,hw,he⟩ := match_mixed B ι π hY hr
  let g := (LinearMap.snd ℂ (Vec k) ℂ).comp P
  have hk (x y) (hx : β x = 0) (hy : β y = 0) :
      tensor (B - pull (pull B ι LinearMap.id) w LinearMap.id) x y = 0 := by
    rw [tensor_sub_pull,hw x hx,hw y hy,h.kernel_pair hp x y hx hy,sub_self]
  obtain ⟨α,γ,hc,_⟩ := cross_recognition (g := g) h.distinct h.spare hY hk
    (h.mixed hp hY hw he)
  exact ⟨w,α,γ,hc⟩

end FiniteHilbert.Segre.Compression
