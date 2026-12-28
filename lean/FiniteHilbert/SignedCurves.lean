import FiniteHilbert.SignedChart
import FiniteHilbert.TerminalArcs

/-!
# Polynomial degenerations through one common chart
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

open Filter

structure Curve (F : ℂ → Point) : Prop where
  form : TerminalQuartic.Curve (fun t ↦ (F t).form)
  sign : ScalarCurve (fun t ↦ (F t).sign)

variable {F : ℂ → Point} {X Y : Classes H}

theorem Curve.shear (h : Curve F) (s : ℂ) : Curve (fun t ↦ (F t).shear s) :=
  ⟨h.form.shear s,h.sign⟩

theorem Curve.unit (h : Curve F) : Curve (fun t ↦ (F t).unit) :=
  ⟨⟨.const _,h.form.b,h.form.a.mul h.form.c,(h.form.a.pow 2).mul h.form.d,
    (h.form.a.pow 3).mul h.form.e⟩,h.form.a.mul h.sign⟩

theorem Curve.word (h : Curve F) (i j : ℕ) :
    VecCurve (fun t ↦ BinaryPencil.word (F t) i j) := by
  have hu : ScalarCurve (fun t ↦ (F t).sign - (F t).form.c) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using h.sign.add ((ScalarCurve.const (-1)).mul h.form.c)
  unfold BinaryPencil.word
  split <;> first
    | exact VecCurve.const _
    | exact (VecCurve.smul hu (.const _)).add
        (VecCurve.smul ((ScalarCurve.const 2).mul h.form.b) (.const _))
    | exact (VecCurve.smul ((ScalarCurve.const (-2)).mul h.form.d) (.const _)).add
        (VecCurve.smul ((ScalarCurve.const 3).mul (h.form.c.add h.sign)) (.const _))

theorem Curve.poly (h : Curve F) : PolynomialCurve (fun t ↦ law (F t)) := by
  apply curve_on_basis B
  intro i j
  simp only [law_basis]
  exact h.word _ _

theorem Curve.specializes (h : Curve F)
    (hs : ∀ t ≠ 0, Has X.out.val (F t)) (ht : Has Y.out.val (F 0)) : Y ≤ X := by
  obtain ⟨s,h₀⟩ := TerminalQuartic.nonzero_chart (ht.valid Y.out.property).1
  have hg := h.shear s
  have ht' := ht.moves (.shear _ s)
  have hy := (chart_iff Y (ht'.valid Y.out.property) h₀).mp ht'
  rw [hy,← ofLaw_rep X,ofLaw_le_iff]
  apply closure_of_curve hg.unit.poly _ 0
  filter_upwards [hg.form.nonzero h₀,eventually_cofinite_ne 0] with t ht' hn
  have hx := (hs t hn).moves (.shear _ s)
  exact (eq_ofLaw_iff X _).mp ((chart_iff X (hx.valid X.out.property) ht').mp hx)

end FiniteHilbert.BinaryPencil
