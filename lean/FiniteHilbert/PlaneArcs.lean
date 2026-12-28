import FiniteHilbert.PlaneClasses
import FiniteHilbert.TerminalFamilies

/-! Polynomial arcs of normalized cubic relations in the presentation space. -/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open HilbertModality.Conics (gl InvertibleMap)
open Vertex Module
variable {u v : Vertex} {z : ℂ → W relH}

def Curve (z : ℂ → W relH) : Prop :=
  ∀ L : Dual ℂ (W relH), PolyOn (id : (Unit → ℂ) → Unit → ℂ)
    (fun t ↦ L (z (t ())))

theorem arc (hz : Curve z) (h₀ : evaluate (z 0) = v.form)
    {φ : Dual ℂ (W relH)} (hφ : ∀ t, φ (z t) = 1)
    (he : ∀ t, t ≠ 0 → Equivalent u.form (evaluate (z t))) :
    algebra v ≤ algebra u := by
  have hne := fun t ↦ Shape.nonzero_of_value (hφ t)
  have hpt : relShape.point (hne 0) = algebra v := (class_iff _ _).mpr
    (by rw [h₀]; exact Equivalent.refl _)
  rw [← hpt]
  refine relShape.line_family (w := fun t : Unit → ℂ ↦ z (t ())) (fun t ↦ hφ _) hz
    (PolyOn.coord id ()) ⟨fun _ ↦ 1,one_ne_zero⟩ (fun t ht ↦ ?_) (fun _ ↦ 0)
  exact (class_iff _ _).mpr (he _ ht).symm

def evalAt (x : V) : Dual ℂ (W relH) := sample (H := relH) (Conics.coords.symm x)

theorem evalAt_eq (x : V) (p : W relH) : evalAt x p = evaluate p x := rfl

theorem arc_at (hz : Curve z) (h₀ : evaluate (z 0) = v.form) (x : V)
    (hx : ∀ t, evaluate (z t) x = 1)
    (he : ∀ t, t ≠ 0 → Equivalent u.form (evaluate (z t))) :
    algebra v ≤ algebra u :=
  arc hz h₀ (φ := evalAt x) hx he

def x2z : Dual ℂ (W relH) :=
  (1/2:ℂ) • (evalAt (1,0,1) + evalAt (-1,0,1)) - evalAt (0,0,1)

theorem x2z_apply (p : W relH) : x2z p =
    (evaluate p (1,0,1) + evaluate p (-1,0,1))/2 - evaluate p (0,0,1) := by
  simp only [x2z,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,
    evalAt_eq,smul_eq_mul]
  ring

theorem Curve.add {w : ℂ → W relH} (hz : Curve z) (hw : Curve w) :
    Curve (fun t ↦ z t + w t) := by
  intro L
  simp only [map_add]
  exact (hz L).add (hw L)

theorem Curve.times (hz : Curve z) : Curve (fun t ↦ t • z t) := by
  intro L
  simp only [map_smul,smul_eq_mul]
  exact (PolyOn.coord id ()).mul (hz L)

theorem Curve.const (p : W relH) : Curve (fun _ ↦ p) :=
  fun _ ↦ .const _ _

theorem Curve.term (p : W relH) (n : ℕ) : Curve (fun t ↦ t^n • p) := by
  intro L
  simp only [map_smul,smul_eq_mul]
  exact ((PolyOn.coord id ()).pow n).mul (.const _ _)

end FiniteHilbert.TernaryCubic
