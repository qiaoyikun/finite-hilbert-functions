import FiniteHilbert.PlaneFrames

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open HilbertModality.Conics (gl InvertibleMap)
open Vertex Module
variable {u v : Vertex} {z : ℂ → W relH}

theorem tangent_le_cusp : algebra .tangent ≤ algebra .cusp := by
  refine arc_at (z := fun t ↦ mon 0 0 2 + mon 1 2 2 +
    t • ((2:ℂ) • mon 0 1 2 + (8/9:ℂ) • mon 0 0 0) + t^2 • mon 0 0 1)
    (((Curve.const _).add (Curve.const _).times).add (Curve.term _ 2))
    ?_ (0,1,1) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; simp only [eval_add,eval_smul,eval_mon]; simp [components]
  intro t ht
  refine via (cusp_frame ht) (show -t^2/3 ≠ 0 from
    div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ht)) (by norm_num)) ?_
  intro x; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]; ring

theorem tangent_le_secant : algebra .tangent ≤ algebra .secant := by
  refine arc (z := fun t ↦ mon 0 0 2 + mon 1 2 2 + t^2 • ((-1:ℂ) • mon 1 1 2))
    ((Curve.const _).add (Curve.term _ 2)) ?_ (φ := x2z) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; rw [x2z_apply]; simp only [eval_add,eval_smul,eval_mon]; simp [components]
  intro t ht
  have hn : (2:ℂ) ≠ 0 := by norm_num
  refine via (factors_frame (mul_ne_zero hn ht) (mul_ne_zero hn (pow_ne_zero 2 ht)) (-1))
    (mul_ne_zero (show (4:ℂ) ≠ 0 by norm_num) (pow_ne_zero 2 ht)) ?_
  intro x; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]; ring

theorem triangle_le_secant : algebra .triangle ≤ algebra .secant := by
  refine arc (z := fun t ↦ mon 0 1 2 + t^2 • mon 2 2 2)
    ((Curve.const _).add (Curve.term _ 2)) ?_
    (φ := evalAt (1,1,1) - evalAt (0,0,1)) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
  · intro t
    rw [LinearMap.sub_apply,evalAt_eq,evalAt_eq]
    simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]
  intro t ht
  refine via (diag one_ne_zero one_ne_zero ht) ht ?_
  intro x; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]; ring

theorem cusp_le_regular (r : Option ℂ) : algebra .cusp ≤ algebra (.regular r) := by
  refine arc_at (z := fun t ↦ mon 0 0 2 + mon 1 1 1 +
    t^4 • (A r • mon 1 2 2) + t^6 • (B r • mon 2 2 2))
    (((Curve.const _).add (Curve.term _ 4)).add (Curve.term _ 6)) ?_ (0,1,0) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components,weier]
    ring
  · intro t; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]
  intro t ht
  have he := weighted (A r) (B r) ht
  convert he using 1
  ext x; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]; ring

theorem secant_le_node : algebra .secant ≤ algebra node := by
  refine arc_at (z := fun t ↦ mon 0 1 2 + mon 2 2 2 + t^3 • mon 1 1 1)
    ((Curve.const _).add (Curve.term _ 3)) ?_ (0,0,1) ?_ ?_
  · ext x
    simp only [eval_add,eval_mon,eval_smul]
    simp [form,components]
    ring
  · intro t; simp only [eval_add,eval_smul,eval_mon]; simp [form,weier,components]
  intro t ht
  apply node_equiv.symm.trans
  refine via (diag (inv_ne_zero ht) ht one_ne_zero) one_ne_zero ?_
  intro x
  simp [crossing,eval_add,eval_smul,eval_mon,components]
  field_simp
  ring

end FiniteHilbert.TernaryCubic
