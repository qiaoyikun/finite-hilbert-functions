import FiniteHilbert.TerminalProjections
import FiniteHilbert.TerminalPerp
import FiniteHilbert.TerminalExtend

/-!
# Transposing the projections of a whole quotient chart

The transposed projections have a common image. Their extensions to
the truncation still have this property and their kernels are exactly
the opposite ideals.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} {u : Marks H} (h : Paired H K)

def adjoint (f : W H →ₗ[ℂ] W H) : W K →ₗ[ℂ] W K :=
  h.flip.polar.symm.toLinearMap.comp (f.dualMap.comp h.flip.polar.toLinearMap)

theorem adjoint_apply (f : W H →ₗ[ℂ] W H) (z w) :
    h.polar z (h.adjoint f w) = h.polar (f z) w := by
  rw [h.polar_symm,h.polar_symm,adjoint]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    LinearMap.dualMap_apply]

theorem adjoint_ext {v w : W K} (he : ∀ z, h.polar z v = h.polar z w) : v = w := by
  apply h.flip.polar.injective
  exact LinearMap.ext fun z ↦ by rw [← h.polar_symm,← h.polar_symm,he]

def onLast (a : Entry u) := h.adjoint (h.left.restrict a)

theorem onLast_mul (a b : Entry u) :
    (h.onLast a).comp (h.onLast b) = h.onLast b := by
  apply LinearMap.ext
  intro w
  apply h.adjoint_ext
  intro z
  rw [LinearMap.comp_apply,onLast,onLast,adjoint_apply,adjoint_apply,adjoint_apply,
    Shape.restrict_mul]

theorem onLast_zero (a : Entry u) (w : W K) :
    h.onLast a w = 0 ↔ w ∈ plane (h.opposite a.point) := by
  rw [plane_opposite,mem_perp]
  constructor
  · intro he z hz
    rw [← h.left.restrict_fix a hz,← h.adjoint_apply]
    exact (congrArg (h.polar z) he).trans (map_zero _)
  intro hw
  apply h.adjoint_ext
  intro z
  rw [onLast,adjoint_apply,map_zero]
  exact hw _ (h.left.restrict_mem a z)

def projection (a : Entry u) := prolong (h.onLast a)

theorem projection_mul (a b : Entry u) (x) :
    h.projection a (h.projection b x) = h.projection b x := by
  rw [projection,projection,prolong_mul,onLast_mul]

theorem projection_zero (a : Entry u) (x) :
    h.projection a x = 0 ↔ x ∈ (h.opposite a.point).J := by
  rw [projection,prolong_zero]
  constructor
  · rintro ⟨z,rfl,hz⟩
    exact (h.onLast_zero a z).mp hz
  intro hx
  let z : W K := ⟨x,(h.right.subspace (h.opposite a.point).mem).1 hx⟩
  exact ⟨z,rfl,(h.onLast_zero a z).mpr hx⟩

end FiniteHilbert.Terminal.Paired
