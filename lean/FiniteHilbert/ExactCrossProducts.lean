import FiniteHilbert.CorrectedCrossTerm
import FiniteHilbert.CrossRecognition

/-! Realize the prescribed cross products with a completely arbitrary residual pair. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}

theorem Frame.exact_cross (h : Frame B t d ξ z β) (hf : FreeRows B t)
    (hp : Complement (rowMap ξ z) β P ι π) :
    ∃ (w : Vec n →ₗ[ℂ] Vec r), ∃ α γ,
      CrossBlock (B - pull (pull B ι LinearMap.id) w LinearMap.id) t d α β γ ∧
      (∀ x, β x = 0 → w x = π x) ∧
      ∀ x, β x = 0 → π x = 0 → γ x = (P x).2 := by
  choose Y hY using fun i ↦ h.onto (basisVector i)
  obtain ⟨w,l,hw,he⟩ := h.correct hf hp hY
  let g := (LinearMap.snd ℂ (Vec k) ℂ).comp P + l.comp π
  obtain ⟨α,γ,hc,hγ⟩ := cross_recognition (g := g) h.distinct h.spare hY
    (h.residual_zero hp hw) (h.adjusted hp hY hw he)
  refine ⟨w,α,γ,hc,hw,fun x hx hπ ↦ ?_⟩
  rw [hγ x hx]
  change (P x).2 + l (π x) = _
  rw [hπ,map_zero,add_zero]

end FiniteHilbert.Segre.Compression
