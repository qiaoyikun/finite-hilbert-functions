import FiniteHilbert.KernelRowMap
import FiniteHilbert.RowComplement
import FiniteHilbert.MixedProducts

/-! Read the kernel and mixed products of the difference in the chosen splitting. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}

theorem Frame.vanish (h : Frame B t d ξ z β) {x : Vec n} (hx : β x = 0) (a : Vec k × ℂ) :
    tensor B (rowMap ξ z a) x = 0 := by
  rw [h.map_row,hx]
  simp [cross]

theorem Frame.kernel_pair (h : Frame B t d ξ z β) (hp : Complement (rowMap ξ z) β P ι π)
    (x y : Vec n) (hx : β x = 0) (hy : β y = 0) :
    tensor B x y = tensor (pull B ι LinearMap.id) (π x) (π y) := by
  rw [tensor_pull,LinearMap.id_apply]
  calc
    _ = tensor B (ι (π x)) y := by
      conv_lhs => rw [hp.decompose x hx,map_add,LinearMap.add_apply,h.vanish hy,zero_add]
    _ = _ := by
      rw [tensor_symm B _ y]
      conv_lhs => rw [hp.decompose y hy,map_add,LinearMap.add_apply,h.vanish (hp.inside _),zero_add]
      exact tensor_symm B _ _

theorem Frame.mixed (h : Frame B t d ξ z β) (hp : Complement (rowMap ξ z) β P ι π)
    (hY : ∀ i, β (Y i) = basisVector i) (hw : ∀ x, β x = 0 → w x = π x)
    (he : ∀ i u, atSlope (t i) (tensor B (Y i) (ι u)) = atSlope (t i) (tensor H (w (Y i)) u))
    (i : Fin k) (x : Vec n) (hx : β x = 0) :
    atSlope (t i) (tensor (B - pull H w LinearMap.id) (Y i) x) = (P x).2 * (t i-d) := by
  rw [tensor_sub_pull,hw x hx,map_sub,← he,← map_sub,← map_sub,
    show x - ι (π x) = rowMap ξ z (P x) from sub_eq_of_eq_add (hp.decompose x hx),
    tensor_symm,h.map_row,hY,cross_basis,map_sub,map_smul,map_smul,atSlope_ray,atSlope_ray,
    smul_eq_mul,smul_eq_mul]
  ring

end FiniteHilbert.Segre.Compression
