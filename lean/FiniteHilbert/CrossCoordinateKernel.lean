import FiniteHilbert.KernelResidual
import FiniteHilbert.SingularBlockModel

/-! Separate the remaining selected row coordinates by pairing with basis lifts. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}
variable {α : Vec n →ₗ[ℂ] Vec k} {γ : Dual ℂ (Vec n)}

theorem Frame.separate (h : Frame B t d ξ z β) (hp : Complement (rowMap ξ z) β P ι π)
    {x : Vec n} (hx : β x = 0) (hq : π x = 0) (hc : (P x).2 = 0)
    (he : ∀ y, tensor B x y = 0) : x = 0 := by
  have hj : x = rowMap ξ z (P x) := by
    simpa only [hq,map_zero,add_zero] using hp.decompose _ hx
  have ha : (P x).1 = 0 := by
    funext i
    obtain ⟨y,hy⟩ := h.onto (basisVector i)
    have hr := he y
    rw [hj,h.map_row,hy,cross_basis,sub_eq_zero] at hr
    exact ray_separate (h.spare i).symm hr
  exact hj.trans (by rw [show P x = 0 from Prod.ext ha hc,map_zero])

theorem Frame.zero_coordinates (h : Frame B t d ξ z β)
    (hp : Complement (rowMap ξ z) β P ι π)
    (hc : CrossBlock (B - pull H w LinearMap.id) t d α β γ)
    (hw : ∀ x, β x = 0 → w x = π x)
    (hg : ∀ x, β x = 0 → π x = 0 → γ x = (P x).2)
    {x : Vec n} (ha : α x = 0) (hl : γ x = 0) (hb : β x = 0) (he : w x = 0) :
    x = 0 := by
  have hp' := (hw x hb).symm.trans he
  apply h.separate hp hb hp' ((hg x hb hp').symm.trans hl)
  intro y
  have hy := hc x y
  rw [tensor_sub_pull,he,map_zero,LinearMap.zero_apply,sub_zero] at hy
  simpa only [ha,hb,hl,cross,Pi.zero_apply,zero_smul,sub_self,smul_zero,
    Finset.sum_const_zero,zero_add] using hy

end FiniteHilbert.Segre.Compression
