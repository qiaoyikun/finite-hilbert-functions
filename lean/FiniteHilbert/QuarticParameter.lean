import FiniteHilbert.QuarticObstructions

/-!
# Recovering the projective parameter

The ratio is normalized to B³/A² on the simple-root chart.
One parameter is shared with the double-double form.
-/

noncomputable section
namespace FiniteHilbert.TerminalQuartic

open Vertex

def Q.parameter (q : Q) : Option ℂ :=
  if q.J = 0 then none else some (-(q.I^3)/(64*q.J^2))

theorem Aligned.eq {p q : Q} (h : Aligned p q) (hp : ¬ Null p) (hq : ¬ Null q) :
    p.parameter = q.parameter := by
  unfold Aligned at h
  have he : p.J = 0 ↔ q.J = 0 := by
    constructor
    · intro hj
      have hi : p.I ≠ 0 := fun h₀ ↦ hp ⟨h₀,hj⟩
      by_contra hn
      exact mul_ne_zero (pow_ne_zero 3 hi) (pow_ne_zero 2 hn)
        (h.trans (by rw [hj]; ring))
    intro hj
    have hi : q.I ≠ 0 := fun h₀ ↦ hq ⟨h₀,hj⟩
    by_contra hn
    exact mul_ne_zero (pow_ne_zero 3 hi) (pow_ne_zero 2 hn)
      (h.symm.trans (by rw [hj]; ring))
  by_cases hj : p.J = 0
  · simp [Q.parameter,hj,he.mp hj]
  have hj' := mt he.mpr hj
  rw [Q.parameter,Q.parameter,if_neg hj,if_neg hj',Option.some.injEq]
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj'))).mpr
  linear_combination -64*h

theorem parameter_regular (t : Option ℂ) : (Q.regular t).parameter = t := by
  cases t with
  | none => norm_num [Q.parameter,Q.regular,Q.J,normal]
  | some s =>
    by_cases hs : s = 0
    · subst s; norm_num [Q.parameter,Q.regular,Q.J,Q.I,normal]
    norm_num [Q.parameter,Q.regular,Q.J,Q.I,normal,hs]
    field_simp
    ring

theorem parameter_double : double.form.parameter = some special := by
  norm_num [Q.parameter,Q.J,Q.I,Vertex.form,special]

theorem null_iff (v : Vertex) : Null v.form ↔ v = Vertex.pure ∨ v = triple := by
  cases v with
  | pure => norm_num [Null,Q.I,Q.J,Vertex.form]
  | triple => norm_num [Null,Q.I,Q.J,Vertex.form,normal]
  | double => norm_num [Null,Q.I,Q.J,Vertex.form]; simp
  | regular t =>
    cases t with
    | none => norm_num [Null,Q.I,Q.J,Vertex.form,Q.regular,normal]; simp
    | some t =>
      by_cases ht : t = 0 <;> norm_num [Null,Q.I,Q.J,Vertex.form,Q.regular,normal,ht] <;> simp

theorem aligned_regular {s t : Option ℂ} (h : (regular t).algebra ≤ (regular s).algebra) :
    t = s := by
  have he := (aligned_below h).eq (by simp [null_iff]) (by simp [null_iff])
  simpa only [Vertex.form,parameter_regular] using he

theorem aligned_double {t : Option ℂ} (h : double.algebra ≤ (regular t).algebra) :
    t = some special := by
  have he := (aligned_below h).eq (by simp [null_iff]) (by simp [null_iff])
  rw [parameter_double] at he
  simpa only [Vertex.form,parameter_regular] using he.symm

end FiniteHilbert.TerminalQuartic
