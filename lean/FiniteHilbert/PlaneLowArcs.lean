import FiniteHilbert.PlaneFrames

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open HilbertModality.Conics (gl InvertibleMap)
open Vertex Module
variable {u v : Vertex} {z : ℂ → W relH}

theorem pure_le_double : algebra .pure ≤ algebra .double := by
  refine arc_at (z := fun t ↦ mon 2 2 2 + t • ((2 : ℂ) • mon 0 2 2) + t^2 • mon 0 0 2)
    (((Curve.const _).add (Curve.const _).times).add (Curve.term _ 2))
    ?_ (0,0,1) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; simp [form,eval_add,eval_mon,components,eval_smul,weier]
  intro t ht
  refine via (affine_frame ht one_ne_zero 1 0) one_ne_zero ?_
  intro x; simp [form,eval_add,eval_mon,components,eval_smul,weier]; ring

theorem double_le_concurrent : algebra .double ≤ algebra .concurrent := by
  refine arc (z := fun t ↦ mon 0 0 2 + t^2 • mon 2 2 2)
    ((Curve.const _).add (Curve.term _ 2)) ?_ (φ := x2z) ?_ ?_
  · ext x; simp only [eval_add,eval_mon,eval_smul]; simp [form,eval_mon,components,sq]
  · intro t; rw [x2z_apply]; simp [form,eval_add,eval_mon,components,eval_smul,weier]
  intro t ht
  refine via (diag one_ne_zero one_ne_zero ht) ht ?_
  intro x; simp [form,eval_add,eval_mon,components,eval_smul,weier]; ring

theorem concurrent_le_tangent : algebra .concurrent ≤ algebra .tangent := by
  refine arc_at (z := fun t ↦ mon 0 0 2 + mon 2 2 2 + t • mon 1 2 2)
    ((Curve.const _).add (Curve.const _).times) ?_ (0,0,1) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; simp [form,eval_add,eval_mon,components,eval_smul,weier]
  intro t ht
  refine via (affine_frame one_ne_zero ht 0 1) one_ne_zero ?_
  intro x; simp [form,eval_add,eval_mon,components,eval_smul,weier]; ring

theorem concurrent_le_triangle : algebra .concurrent ≤ algebra .triangle := by
  refine arc_at (z := fun t ↦ mon 0 0 2 + mon 2 2 2 +
    t • ((2:ℂ) • mon 1 2 2) + t^2 • mon 1 1 2)
    (((Curve.const _).add (Curve.const _).times).add (Curve.term _ 2)) ?_ (0,0,1) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; simp [form,eval_add,eval_mon,components,eval_smul,weier]
  intro t ht
  refine via (factors_frame one_ne_zero (mul_ne_zero Complex.I_ne_zero ht) Complex.I)
    one_ne_zero ?_
  intro x
  simp [form,eval_add,eval_mon,components,eval_smul,weier]
  linear_combination -(t*x.2.1+x.2.2)^2*x.2.2*Complex.I_sq

end FiniteHilbert.TernaryCubic
