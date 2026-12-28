import FiniteHilbert.SplitGenerators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Witness bilinear rank by a pair of dual lists. -/
noncomputable section
open HilbertModality Module LinearMap Matrix
namespace FiniteHilbert.Segre.Kronecker

variable {n k : ℕ} {U V : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {D : U →ₗ[ℂ] Dual ℂ V}

theorem identity_minor (h : k ≤ finrank ℂ (LinearMap.range D)) :
    ∃ (X : Fin k → U) (Y : Fin k → V), Matrix.of (fun i j ↦ D (X i) (Y j)) = 1 := by
  obtain ⟨p,s,he⟩ := SymSq.split_over (show finrank ℂ (Vec k) ≤ finrank ℂ (LinearMap.range D)
    by simpa [Vec] using h)
  obtain ⟨g,hg⟩ := (LinearMap.range D).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
  choose X hx using fun i : Fin k ↦ (s (basisVector i)).property
  let l (j : Fin k) := (LinearMap.proj j).comp (p.comp g)
  choose Y hy using fun j ↦ (Module.evalEquiv ℂ V).surjective (l j)
  refine ⟨X,Y,?_⟩
  ext i j
  rw [Matrix.of_apply,Matrix.one_apply,hx]
  change (Module.evalEquiv ℂ V (Y j)) _ = _
  rw [hy]
  have hv (v : LinearMap.range D) : g v = v := DFunLike.congr_fun hg v
  change p (g ↑(s (basisVector i))) j = _
  rw [hv,he]
  simp [basisVector,Pi.single_apply,eq_comm]

theorem minor_rank {X : Fin k → U} {Y : Fin k → V}
    (h : (Matrix.of fun i j ↦ D (X i) (Y j)).det ≠ 0) :
    k ≤ finrank ℂ (LinearMap.range D) := by
  let w (i : Fin k) := D.rangeRestrict (X i)
  let f : LinearMap.range D →ₗ[ℂ] Vec k :=
    LinearMap.pi fun j ↦ (LinearMap.applyₗ (Y j)).comp (LinearMap.range D).subtype
  have hi : LinearIndependent ℂ w := LinearIndependent.of_comp f
    (Matrix.linearIndependent_rows_of_det_ne_zero h)
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

end FiniteHilbert.Segre.Kronecker
