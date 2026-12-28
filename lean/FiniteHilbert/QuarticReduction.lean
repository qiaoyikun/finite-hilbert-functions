import FiniteHilbert.QuarticVertices

/-!
# Exhaustion of the terminal quartics

A root at y separates simple, double, triple and quadruple roots.
For an ordinary double root, one constant change of coordinates
identifies the exceptional parameter.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.TerminalQuartic

variable {A : LocalModel} {a b c d : ℂ}

theorem simple_root (h : Has A ⟨a,b,c,d,0⟩) (hd : d ≠ 0) :
    ∃ v : Vertex, Has A v.form := by
  let t := -c/(2*d)
  have hz : c + 2*t*d = 0 := by unfold t; field_simp; ring
  have he := h.shear t
  simp only [Q.shear,mul_zero,add_zero,hz] at he
  refine normalize_regular (a := (a+4*t*b+6*t^2*c+4*t^3*d)/d)
    (b := (b+3*t*c+3*t^2*d)/d) ?_
  apply he.scale (t := d) one_ne_zero one_ne_zero
  all_goals simp [normal,hd,mul_div_cancel₀]

theorem ordinary_double (h : Has A ⟨a,0,c,0,0⟩) (ha : a ≠ 0) (hc : c ≠ 0) :
    Has A (Vertex.regular (some special)).form := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-a/(6*c)) (by decide : 0 < 2)
  have hn : s ≠ 0 := by
    rintro rfl
    exact div_ne_zero (neg_ne_zero.mpr ha) (mul_ne_zero (by norm_num) hc)
      (hs.symm.trans (by norm_num))
  have g : Has A ⟨1,0,-1/6,0,0⟩ := by
    apply h.scale (t := a) one_ne_zero hn
    all_goals simp
    rw [hs]
    field_simp
    ring
  have g' := ((g.swap.shear 1).swap.shear (-5/6))
  rw [Vertex.form,Q.regular,if_neg special_ne]
  apply g'.scale (t := 9/8) (r := 9/4) (by norm_num) one_ne_zero
  all_goals norm_num [Q.swap,Q.shear,normal,special]

theorem double_root (h : Has A ⟨a,b,c,0,0⟩) (hc : c ≠ 0) :
    ∃ v : Vertex, Has A v.form := by
  let t := -b/(3*c)
  have hz : b + 3*t*c = 0 := by unfold t; field_simp; ring
  have he := h.shear t
  simp only [Q.shear,mul_zero,add_zero,hz] at he
  by_cases hu : a+4*t*b+6*t^2*c = 0
  · rw [hu] at he
    refine ⟨.double,?_⟩
    apply he.scale (t := c) one_ne_zero one_ne_zero
    all_goals simp [Vertex.form]
  exact ⟨_,ordinary_double he hu hc⟩

theorem triple_root (h : Has A ⟨a,b,0,0,0⟩) (hb : b ≠ 0) :
    Has A Vertex.triple.form := by
  let t := -a/(4*b)
  have hz : a + 4*t*b = 0 := by unfold t; field_simp; ring
  have he := (h.shear t).swap
  simp only [Q.swap,Q.shear,mul_zero,add_zero,hz] at he
  apply he.scale (t := b) one_ne_zero one_ne_zero
  all_goals simp [Vertex.form,normal]

theorem exhaustive (ha : HasHilbert A H) : ∃ v : Vertex, Has A v.form := by
  obtain ⟨a,b,c,d,h⟩ := with_root ha
  by_cases hd : d = 0
  · subst d
    by_cases hc : c = 0
    · subst c
      by_cases hb : b = 0
      · subst b
        refine ⟨.pure,?_⟩
        apply h.scale (t := a) one_ne_zero one_ne_zero
        all_goals simp [Vertex.form]
      exact ⟨.triple,triple_root h hb⟩
    exact double_root h hc
  exact simple_root h hd

theorem algebra_surjective : Function.Surjective Vertex.algebra := by
  intro X
  obtain ⟨v,h⟩ := exhaustive X.out.property
  exact ⟨v,((v.eq_iff X).mpr h).symm⟩

end FiniteHilbert.TerminalQuartic
