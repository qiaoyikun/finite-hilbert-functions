import FiniteHilbert.VaryComplement
import FiniteHilbert.KernelRowSelection
import FiniteHilbert.KernelRowIndependence
import FiniteHilbert.CrossBlockLimit

/-! Every entirely singular pencil belongs to the ordered closure of any cyclic pencil. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}
variable {A : Projection n 2} {L M : Blocks ℂ}
open Collision

theorem Frame.cut (h : Frame B t d ξ z β) (hp : Complement (rowMap ξ z) β P ι π)
    (ha : SymSq.Fixed.Has A L) (hL : Thin L) : Cut A B := by
  classical
  let G := remainderPair B ι π
  have hc (H : Projection r 2) (hr : RegularAway (Finset.univ.image t) H) :
      Cut A (G + pull H π LinearMap.id) := by
    have hk : ∀ i, Regular (tensor (pull (G + pull H π LinearMap.id) ι LinearMap.id))
        (atSlope (t i)) := by
      intro i
      rw [show pull (G + pull H π LinearMap.id) ι LinearMap.id = H from hp.replace B H]
      exact hr.2 _ (Finset.mem_image_of_mem t (Finset.mem_univ i))
    obtain ⟨w,α,γ,hc⟩ := (h.replace hp H).split hp hk
    have he := cross_cut ha hL hp.dim h.distinct h.spare hc
      (pull (G + pull H π LinearMap.id) ι LinearMap.id) w
    simpa only [G,sub_add_cancel] using he
  simpa only [G,remainderPair,sub_add_cancel] using
    cut_residual G π _ hc (pull B ι LinearMap.id)

theorem singular_limit (ha : SymSq.Fixed.Has A L) (hL : Thin L)
    (hs : SingularPencil.Singular B) : SymSq.Fixed.Limit A B := by
  obtain ⟨k,t,d,ξ,z,β,h⟩ := frame_exists hs
  obtain ⟨r,P,ι,π,hp⟩ := complement_exists h.injective h.onto h.kills
  exact cut_iff.mp (h.cut hp ha hL)

end FiniteHilbert.Segre.Compression
