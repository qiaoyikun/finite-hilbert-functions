import FiniteHilbert.TerminalForward

/-!
# Recovering the original coordinates from the opposite chart
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} {u : Marks H} {v : Marks K} {h : Paired H K}

theorem Charts.onLast_poly (c : h.Charts u v) (y : W H) (w : W K) :
    PolyOn (fun b ↦ chartCoords (c.send b)) (fun b ↦ h.polar y (h.onLast b w)) := by
  let L := (h.polar y).comp (retract (W K))
  have hp (i) : PolyOn (fun b ↦ chartCoords (c.send b)) (fun b ↦ (c.send b).q w.val i) := by
    obtain ⟨p,hp⟩ := polynomial_at (u := v) w.val i
    exact ⟨p,fun b ↦ hp (c.send b)⟩
  refine (polynomial_section v L (f := fun b ↦ (c.send b).q w.val) hp).congr fun b ↦ ?_
  rw [c.recover,projection,prolong_val]
  exact congrArg (h.polar y) (retract_val (h.onLast b w))

theorem Charts.backward (c : h.Charts u v) (a : Entry u) (i : ChartIndex H) :
    PolyOn (fun b ↦ chartCoords (c.send b)) (fun b ↦ chartCoords b i) := by
  let x := wordValue H i.1
  let y : W H := ⟨residual a x,(h.left.subspace a.point.mem).1 (residual_mem _ _)⟩
  let L : Dual ℂ (Trunc H) := (LinearMap.proj i.2).comp a.q
  obtain ⟨w,hw⟩ := h.flip.polar.surjective (L.comp (W H).subtype)
  refine ((PolyOn.const _ (L x)).sub (c.onLast_poly y w)).congr fun b ↦ ?_
  rw [onLast,h.adjoint_apply,h.polar_symm,hw]
  change _ = b.q x i.2
  rw [quotient_identity a b x]
  rfl

end FiniteHilbert.Terminal.Paired
