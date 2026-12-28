import FiniteHilbert.CorrectResidualProducts

/-! Record the corrected spare coordinate in the mixed products. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}

theorem Frame.adjusted (h : Frame B t d ξ z β) (hp : Complement (rowMap ξ z) β P ι π)
    (hY : ∀ i, β (Y i) = basisVector i) (hw : ∀ x, β x = 0 → w x = π x)
    {l : Dual ℂ (Vec r)}
    (he : ∀ i u, atSlope (t i) (tensor B (Y i) (ι u)) =
      atSlope (t i) (tensor H (w (Y i)) u) + (t i-d) * l u)
    (i : Fin k) (x : Vec n) (hx : β x = 0) :
    atSlope (t i) (tensor (B - pull H w LinearMap.id) (Y i) x) =
      ((P x).2 + l (π x)) * (t i-d) := by
  have hc : atSlope (t i) (tensor B (Y i) x) -
      atSlope (t i) (tensor B (Y i) (ι (π x))) = (P x).2 * (t i-d) := by
    rw [← map_sub,← map_sub,
      show x - ι (π x) = rowMap ξ z (P x) from sub_eq_of_eq_add (hp.decompose x hx),
      tensor_symm,h.map_row,hY,cross_basis,map_sub,map_smul,map_smul,atSlope_ray,atSlope_ray,
      smul_eq_mul,smul_eq_mul]
    ring
  rw [tensor_sub_pull,hw x hx,map_sub,sub_eq_iff_eq_add.mp hc,he]
  ring

theorem Frame.residual_zero (h : Frame B t d ξ z β) (hp : Complement (rowMap ξ z) β P ι π)
    (hw : ∀ x, β x = 0 → w x = π x)
    (x y) (hx : β x = 0) (hy : β y = 0) :
    tensor (B - pull (pull B ι LinearMap.id) w LinearMap.id) x y = 0 := by
  rw [tensor_sub_pull,hw x hx,hw y hy,h.kernel_pair hp x y hx hy,sub_self]

end FiniteHilbert.Segre.Compression
