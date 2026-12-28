import FiniteHilbert.TerminalCharts
import FiniteHilbert.TerminalPolynomials

/-!
# The annihilator map is polynomial on the whole source chart
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} {u : Marks H} {v : Marks K} {h : Paired H K}

theorem polynomial_projection (h : Paired H K) (L : Dual ℂ (Trunc K)) (x : Trunc K) :
    PolyOn (chartCoords (u := u)) (fun a ↦ L (h.projection a x)) := by
  let w := retract (W K) x
  obtain ⟨z,hz⟩ := h.polar.surjective (L.comp (W K).subtype)
  have he (y : W K) : L y.val = h.polar z y := by rw [hz]; rfl
  have hp := h.left.polynomial_restrict (u := u) (h.flip.polar w) z
  refine ((PolyOn.const _ (L x)).add (hp.sub (.const _ (L w.val)))).congr fun a ↦ ?_
  rw [projection,prolong_apply,map_add,Submodule.coe_sub,map_sub]
  change _ = L x + (L (h.onLast a w).val - L w.val)
  rw [he (h.onLast a w),onLast,h.adjoint_apply,polar_symm]

theorem Charts.forward (c : h.Charts u v) (i : ChartIndex K) :
    PolyOn chartCoords (fun a ↦ chartCoords (c.send a) i) :=
  h.polynomial_projection ((LinearMap.proj i.2).comp c.q) (wordValue K i.1)

end FiniteHilbert.Terminal.Paired
