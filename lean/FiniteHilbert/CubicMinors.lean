import FiniteHilbert.SignedQuartic

/-!
# Recovering the six Plücker coordinates
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

@[ext] structure Four where
  x : ℂ
  y : ℂ
  z : ℂ
  w : ℂ

def bracket (x y u v : ℂ) := x*v-y*u

def tag (v w : Four) : Point :=
  ⟨⟨bracket v.x v.y w.x w.y,
    bracket v.x v.z w.x w.z / 2,
    (bracket v.x v.w w.x w.w + 3*bracket v.y v.z w.y w.z) / 6,
    bracket v.y v.w w.y w.w / 2,bracket v.z v.w w.z w.w⟩,
    (bracket v.x v.w w.x w.w - 3*bracket v.y v.z w.y w.z) / 6⟩

theorem plucker (v w : Four) : (tag v w).form.I = 3*(tag v w).sign^2 := by
  simp only [tag,bracket,Q.I]
  ring

theorem tag02 (v w : Four) : bracket v.x v.z w.x w.z = 2*(tag v w).form.b := by
  simp only [tag]
  ring

theorem tag03 (v w : Four) :
    bracket v.x v.w w.x w.w = 3*((tag v w).form.c+(tag v w).sign) := by
  simp only [tag]
  ring

theorem tag12 (v w : Four) :
    bracket v.y v.z w.y w.z = (tag v w).form.c-(tag v w).sign := by
  simp only [tag]
  ring

theorem tag13 (v w : Four) : bracket v.y v.w w.y w.w = 2*(tag v w).form.d := by
  simp only [tag]
  ring

def Four.change (v : Four) (a b c d : ℂ) : Four :=
  ⟨a^3*v.x+3*a^2*b*v.y+3*a*b^2*v.z+b^3*v.w,
    a^2*c*v.x+(a^2*d+2*a*b*c)*v.y+(2*a*b*d+b^2*c)*v.z+b^2*d*v.w,
    a*c^2*v.x+(2*a*c*d+b*c^2)*v.y+(a*d^2+2*b*c*d)*v.z+b*d^2*v.w,
    c^3*v.x+3*c^2*d*v.y+3*c*d^2*v.z+d^3*v.w⟩

set_option maxHeartbeats 2400000 in
theorem tag_change (v w : Four) (a b c d : ℂ) :
    tag (v.change a b c d) (w.change a b c d) = (tag v w).change a b c d (a*d-b*c) := by
  ext <;> simp only [tag,bracket,Four.change,Point.change,Q.change,Q.times] <;> ring

end FiniteHilbert.BinaryPencil
