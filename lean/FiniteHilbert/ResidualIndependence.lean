import FiniteHilbert.SpareSlopeIndependence
import FiniteHilbert.LiftResidualKernel

/-! Independent residual kernels at the nodes even when the complement is singular. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}

theorem Frame.in_kernel (h : Frame B t d ξ z β) (i : Fin k) :
    member (tensor B) (atSlope (t i)) (ξ i) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  change atSlope (t i) (tensor B (ξ i) x) = 0
  rw [h.row,map_smul,atSlope_ray,sub_self,smul_zero]

theorem Frame.in_spare (h : Frame B t d ξ z β) :
    member (tensor B) (atSlope d) z = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  change atSlope d (tensor B z x) = 0
  rw [h.last,map_smul,atSlope_ray,sub_self,smul_zero]

theorem Frame.residual_independent (h : Frame B t d ξ z β) (hf : FreeRows B t)
    (hp : Complement (rowMap ξ z) β P ι π)
    (u : Fin k → Vec r)
    (hu : ∀ i, member (tensor (pull B ι LinearMap.id)) (atSlope (t i)) (u i) = 0)
    (hs : ∑ i, u i = 0) (j : Fin k) : u j = 0 := by
  choose y hy hy' he using fun i ↦ h.lift_kernel hp (hu i)
  let a := P (∑ i, y i)
  have hb : β (∑ i, y i) = 0 := by simp only [map_sum,hy,Finset.sum_const_zero]
  have hπ : π (∑ i, y i) = 0 := by simp only [map_sum,hy',hs]
  have ha : ∑ i, y i = (∑ i, a.1 i • ξ i) + a.2 • z := by
    simpa only [hπ,map_zero,add_zero] using hp.decompose _ hb
  have hd : ∑ i, (y i - a.1 i • ξ i) = a.2 • z := by
    rw [Finset.sum_sub_distrib,ha,add_sub_cancel_left]
  have hn := hf.spare_sum h.spare (ξ := fun i ↦ y i - a.1 i • ξ i)
    (fun i ↦ by rw [map_sub,he,map_smul,h.in_kernel,smul_zero,sub_self])
    (by rw [hd,map_smul,h.in_spare,smul_zero]) j
  have hz : π (ξ j) = 0 := by
    simpa only [rowMap_apply,combine_basis,zero_smul,add_zero] using
      hp.kill (basisVector j,0)
  rw [← hy',sub_eq_zero.mp hn,map_smul,hz,smul_zero]

end FiniteHilbert.Segre.Compression
