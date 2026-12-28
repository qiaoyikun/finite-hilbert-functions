import FiniteHilbert.QuarticChart

/-!
# Polynomial families of terminal quartics in a common chart

The hypothesis on the leading coefficient is required only at
the special point, and can always be arranged by a fixed shear.
-/

noncomputable section
open HilbertModality Filter
namespace FiniteHilbert.TerminalQuartic

structure Curve (f : ℂ → Q) : Prop where
  a : ScalarCurve (fun t ↦ (f t).a)
  b : ScalarCurve (fun t ↦ (f t).b)
  c : ScalarCurve (fun t ↦ (f t).c)
  d : ScalarCurve (fun t ↦ (f t).d)
  e : ScalarCurve (fun t ↦ (f t).e)

variable {f : ℂ → Q} {X Y : Classes H}

theorem Curve.shear (h : Curve f) (s : ℂ) : Curve (fun t ↦ (f t).shear s) :=
  ⟨(((h.a.add ((ScalarCurve.const (4*s)).mul h.b)).add
    ((ScalarCurve.const (6*s^2)).mul h.c)).add ((ScalarCurve.const (4*s^3)).mul h.d)).add
    ((ScalarCurve.const (s^4)).mul h.e),
   ((h.b.add ((ScalarCurve.const (3*s)).mul h.c)).add ((ScalarCurve.const (3*s^2)).mul h.d)).add
    ((ScalarCurve.const (s^3)).mul h.e),
   (h.c.add ((ScalarCurve.const (2*s)).mul h.d)).add ((ScalarCurve.const (s^2)).mul h.e),
   h.d.add ((ScalarCurve.const s).mul h.e),h.e⟩

theorem Curve.coeff (h : Curve f) (i : ℕ) : ScalarCurve (fun t ↦ (f t).coeff i) := by
  by_cases h₁ : i = 1
  · simpa only [Q.coeff,if_pos h₁] using h.b
  by_cases h₂ : i = 2
  · simpa only [Q.coeff,if_neg h₁,if_pos h₂] using h.a.mul h.c
  by_cases h₃ : i = 3
  · simpa only [Q.coeff,if_neg h₁,if_neg h₂,if_pos h₃] using (h.a.pow 2).mul h.d
  simpa only [Q.coeff,if_neg h₁,if_neg h₂,if_neg h₃] using (h.a.pow 3).mul h.e

theorem Curve.nonzero (h : Curve f) (ha : (f 0).a ≠ 0) :
    ∀ᶠ t in cofinite, (f t).a ≠ 0 := by
  obtain ⟨p,hp⟩ := h.a
  have hn : p ≠ 0 := fun he ↦ ha ((hp 0).trans (by rw [he,Polynomial.eval_zero]))
  rw [eventually_cofinite]
  exact (Polynomial.finite_setOf_isRoot hn).subset fun x hx ↦ (hp x).symm.trans (not_ne_iff.mp hx)

theorem Curve.specializes (h : Curve f)
    (hs : ∀ t ≠ 0, Has X.out.val (f t)) (ht : Has Y.out.val (f 0)) : Y ≤ X := by
  obtain ⟨s,h₀⟩ := nonzero_chart (ht.ne_zero Y.out.property)
  have hg := h.shear s
  have hy := (chart_iff Y h₀).mp (ht.shear s)
  rw [hy,← ofLaw_rep X,ofLaw_le_iff]
  apply closure_of_curve (ScalarTail.poly frame hg.coeff) _ 0
  filter_upwards [hg.nonzero h₀,eventually_cofinite_ne 0] with t ht' ht
  exact (eq_ofLaw_iff X _).mp ((chart_iff X ht').mp ((hs t ht).shear s))

theorem pure_below (X : Classes H) : Has Y.out.val ⟨1,0,0,0,0⟩ → Y ≤ X := by
  intro hy
  obtain ⟨a,b,c,d,h⟩ := with_root X.out.property
  obtain ⟨s,hs⟩ := nonzero_chart (h.ne_zero X.out.property)
  let q := Q.unit ((⟨a,b,c,d,0⟩ : Q).shear s)
  have hq : Has X.out.val q := (unit_iff hs).mpr (h.shear _)
  let f (t : ℂ) : Q := ⟨1,t*q.b,t^2*q.c,t^3*q.d,t^4*q.e⟩
  have hf : Curve f := ⟨ScalarCurve.const _,ScalarCurve.param.mul (.const _),
    (ScalarCurve.param.pow 2).mul (.const _),(ScalarCurve.param.pow 3).mul (.const _),
    (ScalarCurve.param.pow 4).mul (.const _)⟩
  apply hf.specializes _ (by simpa [f] using hy : Has Y.out.val (f 0))
  intro t ht
  apply hq.scale (t := 1) one_ne_zero ht
  all_goals simp [f,q,Q.unit]

end FiniteHilbert.TerminalQuartic
