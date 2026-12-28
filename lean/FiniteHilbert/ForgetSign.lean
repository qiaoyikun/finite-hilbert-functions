import FiniteHilbert.SignedDiagram
import FiniteHilbert.QuarticHasse

/-!
# Forgetting the sign of the quartic

The finite signed parameter t maps to −27/(64 t²), with the
usual conventions at zero and infinity.
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

abbrev Unsigned := TerminalQuartic.Vertex

def forgetParameter : Option ℂ → Option ℂ
  | none => some 0
  | some t => if t = 0 then none else some (TerminalQuartic.special/t^2)

def forget : Vertex → Unsigned
  | .pure => .pure
  | .triple => .triple
  | .plus | .minus => .double
  | .regular t => .regular (forgetParameter t)

theorem Moves.unsigned {A : LocalModel} (h : Moves p q)
    (hu : TerminalQuartic.Has A p.form) : TerminalQuartic.Has A q.form := by
  induction h with
  | refl _ => exact hu
  | swap _ => exact hu.swap
  | shear _ s => exact hu.shear s
  | @stretch p s l hs hl =>
    apply hu.scale (t := l⁻¹) one_ne_zero hs
    all_goals
      simp [Point.stretch]
      field_simp
    all_goals ring
  | trans _ _ ih jh => exact jh (ih hu)

theorem unsigned_normal (t : ℂ) :
    TerminalQuartic.Has (TerminalQuartic.diagram (forget (regular (some t)))).out.val
      (regular (some t)).point.form := by
  have h := TerminalQuartic.diagram_has (forget (regular (some t)))
  by_cases ht : t = 0
  · subst t
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3/4 : ℂ) (by decide : 0 < 2)
    have hn : r ≠ 0 := by rintro rfl; norm_num at hr
    simp only [forget,forgetParameter,if_pos rfl,TerminalQuartic.Vertex.form,Q.regular] at h
    simpa [hr,forget,forgetParameter,Vertex.point,TerminalQuartic.normal] using h.weight hn
  let s := TerminalQuartic.special/t^2
  have hs : s ≠ 0 := div_ne_zero TerminalQuartic.special_ne (pow_ne_zero _ ht)
  let r := t/(-3/4)
  have hr : r ≠ 0 := div_ne_zero ht (by norm_num)
  have h₁ : r^3*s = t := by unfold r s TerminalQuartic.special; field_simp; ring
  have h₂ : r^2*s = -3/4 := by unfold r s TerminalQuartic.special; field_simp; ring
  change TerminalQuartic.Has _ (TerminalQuartic.Vertex.regular _).form at h
  rw [TerminalQuartic.Vertex.form,forgetParameter,if_neg ht,Q.regular,if_neg hs] at h
  have he := h.weight hr
  rw [h₁,h₂] at he
  exact he

theorem unsigned_point (v : Vertex) :
    TerminalQuartic.Has (TerminalQuartic.diagram (forget v)).out.val v.point.form := by
  rcases v with _|_|_|_|(_|t)
  · exact TerminalQuartic.diagram_has _
  · exact TerminalQuartic.diagram_has _
  · exact TerminalQuartic.diagram_has _
  · apply (TerminalQuartic.diagram_has .double).scale (t := -1) one_ne_zero one_ne_zero
    all_goals norm_num [Vertex.point,TerminalQuartic.Vertex.form]
  · simpa [forget,forgetParameter,TerminalQuartic.Vertex.form,Q.regular,
      TerminalQuartic.normal,Vertex.point] using TerminalQuartic.diagram_has (.regular (some 0))
  exact unsigned_normal t

def project (X : Classes H) : Classes TerminalQuartic.H :=
  TerminalQuartic.diagram (forget (diagram.symm X))

theorem project_diagram (v : Vertex) :
    project (diagram v) = TerminalQuartic.diagram (forget v) := by simp [project]

theorem project_has {X : Classes H} (h : Has X.out.val p) :
    TerminalQuartic.Has (project X).out.val p.form := by
  obtain ⟨v,hm⟩ := normalize (h.valid X.out.property)
  have he : X = diagram v := (v.eq_iff X).mpr (h.moves hm)
  rw [he,project_diagram]
  exact hm.symm.unsigned (unsigned_point v)

end FiniteHilbert.BinaryPencil
