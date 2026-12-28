import FiniteHilbert.PencilDeterminantMap
import FiniteHilbert.DeterminantQuartic
import FiniteHilbert.PencilDeterminants

/-! Comparison of a determinant in any regular chart with a quartic class. -/
noncomputable section
open HilbertModality FiniteHilbert.TerminalQuartic FiniteHilbert.SymSq
open FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Four

variable {A : Projection 4 2} {x : Classes [1,4,2]} {q p : Q} {k : ℂ}

theorem scale_by_line {Y : LocalModel} (hp : Has Y p)
    (h : ∀ s : ℂ, (p.shear s).a = k * (q.shear s).a) : Has Y q := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h (-1)
  have h4 := h (-2)
  simp only [Q.shear] at h0 h1 h2 h3 h4
  refine hp.scale (r := 1) (s := 1) (t := k) one_ne_zero one_ne_zero ?_ ?_ ?_ ?_ ?_
  · linear_combination h0
  · linear_combination (8*h1-8*h3-h2+h4)/48
  · linear_combination (16*h1+16*h3-h2-h4-30*h0)/144
  · linear_combination (h2-h4-2*h1+2*h3)/48
  · linear_combination (h2+h4-4*h1-4*h3+6*h0)/24

theorem detMap_quartic (a : RegularClasses 4) :
    detMap quartic (by decide) a = TerminalQuartic.diagram (determinant a) := by
  obtain ⟨L,u,hx,hu,he⟩ := determinant_spec a
  exact (detMap_apply quartic (by decide) hx hu).trans he

theorem det_chart (h : Regular (tensor A) first) (hx : law A ∈ orbit x)
    (he : ∀ s : ℂ, detAt 4 (law A) 1 s = k * (q.shear s).a) :
    ∃ v, HasDet x v ∧ Has (TerminalQuartic.diagram v).out.val q := by
  obtain ⟨L,hl⟩ := record (op h)
  have hr : Represents L x := ⟨A,h,hx,hl⟩
  obtain ⟨u,hu⟩ := hr.roots
  let a : RegularClasses 4 := ⟨x,hr.regular⟩
  refine ⟨determinant a,determinant_spec a,?_⟩
  rw [← detMap_quartic,detMap_apply quartic (by decide) (x := a) hr hu]
  apply scale_by_line (k := k / leading 4 (law A)) (presented_quartic u)
  intro s
  rw [root_value,div_mul_eq_mul_div,eq_div_iff (leading_iff.mpr h),← he,evaluation h hl,hu,mul_comm]

end FiniteHilbert.Segre.Four
