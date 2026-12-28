import FiniteHilbert.QuarticReadback

/-!
# The square test after removing the cubic term
-/

noncomputable section
namespace FiniteHilbert.TerminalQuartic

open Vertex

def Q.last (q : Q) : ℂ :=
  q.a^3*q.e - 4*q.a^2*q.b*q.d + 6*q.a*q.b^2*q.c - 3*q.b^4

def center (c d e : ℂ) : Q := ⟨1,0,c,d,e⟩

variable {X : Classes H} {q : Q} {c d e : ℂ}

theorem center_has (h : Has X.out.val q) (ha : q.a ≠ 0) :
    Has X.out.val (center q.minor q.squareTest q.last) := by
  have h' := (((unit_iff ha).mpr h).swap.shear (-q.b)).swap
  have he : center q.minor q.squareTest q.last =
      (q.unit.swap.shear (-q.b)).swap := by
    ext <;> simp only [center,Q.minor,Q.squareTest,Q.last,Q.swap,Q.unit,Q.shear] <;> ring
  exact he.symm ▸ h'

theorem pure_center (h : Has (diagram Vertex.pure).out.val (center c d e)) :
    c = 0 ∧ d = 0 ∧ e = 0 := by
  obtain ⟨a,b,r,s,l,he⟩ := change_between (diagram_has Vertex.pure) h
  have h₁ : (center c d e).minor = 0 := by
    rw [he]
    simp only [Q.minor,Q.change,Q.times,Vertex.form]
    ring
  have h₂ : (center c d e).squareTest = 0 := by
    rw [he]
    simp only [Q.squareTest,Q.change,Q.times,Vertex.form]
    ring
  have h₃ : (center c d e).last = 0 := by
    rw [he]
    simp only [Q.last,Q.change,Q.times,Vertex.form]
    ring
  simpa [center,Q.minor,Q.squareTest,Q.last] using And.intro h₁ (And.intro h₂ h₃)

theorem double_center (h : Has (diagram double).out.val (center c d e)) :
    d = 0 ∧ e = 9*c^2 := by
  obtain ⟨a,b,r,s,l,he⟩ := change_between (diagram_has double) h
  have h₁ : (center c d e).squareTest = 0 := by
    rw [he]
    simp only [Q.squareTest,Q.change,Q.times,Vertex.form]
    ring
  have h₂ : (center c d e).last = 9*(center c d e).minor^2 := by
    rw [he]
    simp only [Q.last,Q.minor,Q.change,Q.times,Vertex.form]
    ring
  simpa [center,Q.minor,Q.squareTest,Q.last] using And.intro h₁ h₂

theorem center_double (h : Has X.out.val (center c 0 (9*c^2))) (hc : c ≠ 0) :
    X = diagram double := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-1/(3*c)) (by decide : 0 < 2)
  have hn : s ≠ 0 := by
    rintro rfl
    exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hc)
      (hs.symm.trans (by norm_num))
  have h' : Has X.out.val (center (-1/3) 0 1) := by
    apply h.scale (t := 1) one_ne_zero hn
    all_goals norm_num [center]
    · rw [hs]; field_simp; ring
    rw [show s^4 = (s^2)^2 by ring,hs]
    field_simp
    ring
  have g := ((h'.shear 1).swap.shear (-1/2)).swap
  apply (double.eq_iff _).mpr
  apply g.scale (t := 2/3) one_ne_zero one_ne_zero
  all_goals norm_num [Q.shear,Q.swap,Vertex.form,center]


theorem center_square_iff (h : Has X.out.val (center c d e)) :
    d = 0 ∧ e = 9*c^2 ↔ X = diagram Vertex.pure ∨ X = diagram double := by
  constructor
  · rintro ⟨rfl,rfl⟩
    by_cases hc : c = 0
    · subst c
      left
      apply (Vertex.pure.eq_iff _).mpr
      simpa [center,Vertex.form] using h
    exact Or.inr (center_double h hc)
  rintro (rfl|rfl)
  · obtain ⟨rfl,rfl,rfl⟩ := pure_center h
    simp
  exact double_center h

theorem center_ordinary (h : Has X.out.val (center c d e)) (hs : ¬ (d = 0 ∧ e = 9*c^2)) :
    (Null (center c d e) → X = diagram triple) ∧
    (¬ Null (center c d e) → X = diagram (regular (center c d e).parameter)) := by
  have hn := mt (center_square_iff h).mpr hs
  exact ordinary_readback h (fun hp ↦ hn (.inl hp)) (fun hd ↦ hn (.inr hd))

end FiniteHilbert.TerminalQuartic
