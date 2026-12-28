import FiniteHilbert.QuarticLabels
import FiniteHilbert.QuarticSquares

/-!
# Exact arithmetic for a centered quartic
-/

namespace FiniteHilbert.TerminalQuartic

def ordinaryLabel (i j : ℚ) : Label :=
  if j = 0 then
    if i = 0 then .triple else .regular none
  else .regular (some (-(i^3)/(64*j^2)))

def centeredLabel (c d e : ℚ) : Label :=
  if d = 0 ∧ e = 9*c^2 then
    if c = 0 then .pure else .double
  else ordinaryLabel (e+3*c^2) (c*e-d^2-c^3)

variable {X : Classes H} {c d e i j : ℚ}

theorem ordinaryLabel_correct (h : Has X.out.val (center c d e))
    (hs : ¬ (d = 0 ∧ e = 9*c^2))
    (hi : (i : ℂ) = (center c d e).I) (hj : (j : ℂ) = (center c d e).J) :
    X = diagram (ordinaryLabel i j).vertex := by
  have ho := center_ordinary h (by exact_mod_cast hs)
  have h₀ : (center c d e).I = 0 ↔ i = 0 := by rw [← hi]; simp
  have h₁ : (center c d e).J = 0 ↔ j = 0 := by rw [← hj]; simp
  have hn : Null (center c d e) ↔ i = 0 ∧ j = 0 := and_congr h₀ h₁
  by_cases hj' : j = 0
  · by_cases hi' : i = 0
    · simpa [ordinaryLabel,hj',hi',Label.vertex] using ho.1 (hn.mpr ⟨hi',hj'⟩)
    have he := ho.2 fun hq ↦ hi' (hn.mp hq).1
    simpa [ordinaryLabel,hi',hj',Label.vertex,Q.parameter,h₁] using he
  have he := ho.2 fun hq ↦ hj' (hn.mp hq).2
  simpa [ordinaryLabel,hj',Label.vertex,Q.parameter,h₁,← hi,← hj] using he

theorem centeredLabel_correct (h : Has X.out.val (center c d e)) :
    X = diagram (centeredLabel c d e).vertex := by
  rw [centeredLabel]
  split
  next hs =>
    obtain ⟨rfl,rfl⟩ := hs
    split
    next hc =>
      subst c
      apply (Vertex.pure.eq_iff _).mpr
      simpa [center,Vertex.form] using h
    next hc =>
      apply center_double _ (by exact_mod_cast hc : (c : ℂ) ≠ 0)
      simpa using h
  next hs =>
    apply ordinaryLabel_correct h hs
    · simp [Q.I,center]
    simp [Q.J,center]

end FiniteHilbert.TerminalQuartic
