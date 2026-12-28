import FiniteHilbert.TerminalPlanes
import FiniteHilbert.PresentationSection
import HilbertModality.CubicHyperplane

/-!
# Projections associated to normalized marks

The projection onto the ideal along the span of the marks has a
fixed kernel throughout the chart.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {u : Marks H} {r : ℕ}

def sectionMap (u : Marks H) : Vec (radicalDim H + 1) →ₗ[ℂ] Trunc H :=
  (Pi.basisFun ℂ _).constr ℂ u

theorem section_basis (u : Marks H) (i) : sectionMap u (basisVector i) = u i := by
  rw [show basisVector i = Pi.basisFun ℂ _ i from (Pi.basisFun_apply _ _ _).symm]
  exact Basis.constr_basis _ _ _ _

theorem section_apply (u : Marks H) (x) : sectionMap u x = ∑ i, x i • u i := by
  conv_lhs => rw [← expand x]
  simp [section_basis]

theorem on_section (a : Entry u) (x) : a.q (sectionMap u x) = x := by
  rw [section_apply]
  simp only [map_sum,map_smul,a.norm.1,expand]

def residual (a : Entry u) : Trunc H →ₗ[ℂ] Trunc H :=
  LinearMap.id - (sectionMap u).comp a.q

theorem residual_apply (a : Entry u) (z) :
    residual a z = z - sectionMap u (a.q z) := rfl

theorem residual_mem (a : Entry u) (z) : residual a z ∈ a.point.J := by
  rw [← a.norm.2,residual_apply,map_sub,on_section,sub_self]

theorem residual_fix (a : Entry u) {z} (hz : z ∈ a.point.J) : residual a z = z := by
  rw [residual_apply,(a.norm.2 _).mpr hz,map_zero,sub_zero]

theorem residual_mul (a b : Entry u) (z) :
    residual a (residual b z) = residual a z := by
  rw [residual_apply b,map_sub,residual_apply a (sectionMap u _),on_section,sub_self,sub_zero]

theorem quotient_identity (a b : Entry u) (z) :
    b.q z = a.q z - a.q (residual b (residual a z)) := by
  rw [residual_mul,residual_apply,map_sub,on_section]
  abel

namespace Shape
variable (h : Shape H r)

def restrict (a : Entry u) : W H →ₗ[ℂ] W H :=
  (residual a).restrict fun z _ ↦ (h.subspace a.point.mem).1 (residual_mem a z)

theorem restrict_val (a : Entry u) (z : W H) :
    (h.restrict a z).val = residual a z.val := rfl

theorem restrict_mem (a : Entry u) (z) : h.restrict a z ∈ plane a.point :=
  residual_mem a _

theorem restrict_fix (a : Entry u) {z} (hz : z ∈ plane a.point) : h.restrict a z = z :=
  Subtype.ext (residual_fix a hz)

theorem restrict_mul (a b : Entry u) (z) : h.restrict a (h.restrict b z) = h.restrict a z :=
  Subtype.ext (residual_mul a b z.val)

end Shape

end FiniteHilbert.Terminal
