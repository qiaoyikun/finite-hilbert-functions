import FiniteHilbert.SignedQuotient

/-!
# Reading the signed parameter before any normalization
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

def Point.parameter (p : Point) : Option ℂ :=
  if p.sign = 0 then none else some (-p.form.J / p.sign^3)

theorem Moves.parameter (h : Moves p q) : q.parameter = p.parameter := by
  obtain ⟨z,hz,hk,_,hj⟩ := h.relative
  simp only [Point.parameter,hk,hj,mul_eq_zero,not_false_eq_true,hz,false_or]
  split
  · rfl
  rename_i hp
  congr 1
  field_simp
  ring

theorem Has.parameter {v : Vertex} (h : Has (diagram v).out.val p) :
    p.parameter = v.point.parameter := by
  obtain ⟨w,hm⟩ := normalize (h.valid (diagram v).out.property)
  have he : v = w := diagram.injective ((w.eq_iff _).mpr (h.moves hm))
  rw [he,hm.parameter]

theorem regular_parameter (t : Option ℂ) : (regular t).point.parameter = t := by
  cases t <;> simp [Point.parameter,Vertex.point,Q.J]

def recover (u : Unsigned) (t : Option ℂ) : Vertex :=
  match u with
  | .pure => .pure
  | .triple => .triple
  | .double => if t = some 1 then .plus else .minus
  | .regular _ => .regular t

theorem recover_forget (v : Vertex) : recover (forget v) v.point.parameter = v := by
  rcases v with _|_|_|_|(_|t) <;> norm_num [recover,forget,Vertex.point,Point.parameter,Q.J]

theorem readback (h : Has X.out.val p) :
    diagram (recover (TerminalQuartic.diagram.symm (project X)) p.parameter) = X := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  rw [project_diagram,OrderIso.symm_apply_apply,h.parameter,recover_forget]

end FiniteHilbert.BinaryPencil
