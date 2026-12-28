import FiniteHilbert.SignedQuartic

/-!
# Normal forms for the signed quartic
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

inductive Vertex where
  | pure
  | triple
  | plus
  | minus
  | regular (t : Option ℂ)

open Vertex

def Vertex.point : Vertex → Point
  | pure => ⟨⟨1,0,0,0,0⟩,0⟩
  | triple => ⟨⟨0,0,0,1,0⟩,0⟩
  | plus => ⟨⟨0,0,1,0,0⟩,1⟩
  | minus => ⟨⟨0,0,-1,0,0⟩,1⟩
  | regular none => ⟨⟨1,0,0,1,0⟩,0⟩
  | regular (some t) => ⟨⟨t,-3/4,0,1,0⟩,1⟩

def Vertex.value : Vertex → ℂ
  | regular (some t) => t
  | plus => 1
  | minus => -1
  | _ => 0

theorem Vertex.valid (v : Vertex) : v.point.valid := by
  rcases v with _|_|_|_|(_|t) <;> constructor
  all_goals first
    | (norm_num [point,Q.I]; done)
    | (intro he
       have ha := congrArg Q.a he
       have hc := congrArg Q.c he
       have hd := congrArg Q.d he
       norm_num [point,show (0 : Q).a = 0 from rfl,show (0 : Q).c = 0 from rfl,
         show (0 : Q).d = 0 from rfl] at ha hc hd)

theorem finite_J (t : ℂ) : (regular (some t)).point.form.J = -t := by
  simp [point,Q.J]

end FiniteHilbert.BinaryPencil
