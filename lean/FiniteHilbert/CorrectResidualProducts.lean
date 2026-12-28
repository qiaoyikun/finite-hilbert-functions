import FiniteHilbert.MixedRowCorrection
import FiniteHilbert.ResidualIndependence

/-! Match all mixed products up to the one remaining scalar coordinate. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}

theorem Frame.correct (h : Frame B t d ξ z β) (hf : FreeRows B t)
    (hp : Complement (rowMap ξ z) β P ι π) (hY : ∀ i, β (Y i) = basisVector i) :
    ∃ (w : Vec n →ₗ[ℂ] Vec r) (g : Dual ℂ (Vec r)), (∀ x, β x = 0 → w x = π x) ∧
      ∀ i u, atSlope (t i) (tensor B (Y i) (ι u)) =
        atSlope (t i) (tensor (pull B ι LinearMap.id) (w (Y i)) u) + (t i-d) * g u := by
  let D (i) := member (tensor (pull B ι LinearMap.id)) (atSlope (t i))
  have hs (i) (u v : Vec r) : D i u v = D i v u :=
    congrArg (atSlope (t i)) (tensor_symm _ _ _)
  obtain ⟨g,v,hv⟩ := correct_rows hs (h.residual_independent hf hp)
    (a := fun i ↦ t i-d) (fun i ↦ sub_ne_zero.mpr (h.spare i).symm)
    (fun i ↦ (member (tensor B) (atSlope (t i)) (Y i)).comp ι)
  obtain ⟨w,hw,he⟩ := extend_values hY π v
  refine ⟨w,g,hw,fun i u ↦ ?_⟩
  rw [he]
  exact DFunLike.congr_fun (hv i) u

end FiniteHilbert.Segre.Compression
