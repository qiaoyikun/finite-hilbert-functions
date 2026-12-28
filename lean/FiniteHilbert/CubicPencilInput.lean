import FiniteHilbert.SignedParameter
import FiniteHilbert.SignedLabelsZ
import FiniteHilbert.CubicOutputChange
import FiniteHilbert.QuarticInput

/-!
# Factorization-free classification of two rows of cubic products
-/
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil


structure Row where
  x : ℚ
  y : ℚ
  z : ℚ
  w : ℚ
  deriving Repr, DecidableEq

noncomputable def Row.cast (r : Row) : Four := ⟨r.x,r.y,r.z,r.w⟩

structure Input where
  r : Row
  s : Row
  deriving Repr, DecidableEq

namespace Input

def quartic (x : Input) : TerminalQuartic.Input :=
  let p := x.r
  let q := x.s
  ⟨p.x*q.y - p.y*q.x,(p.x*q.z-p.z*q.x)/2,
   (p.x*q.w-p.w*q.x+3*(p.y*q.z-p.z*q.y))/6,(p.y*q.w-p.w*q.y)/2,p.z*q.w-p.w*q.z⟩

def sign (x : Input) : ℚ :=
  (x.r.x*x.s.w - x.r.w*x.s.x - 3*(x.r.y*x.s.z-x.r.z*x.s.y))/6

def cubic (x : Input) : ℚ :=
  let q := x.quartic
  q.a*q.c*q.e + 2*q.b*q.c*q.d - q.a*q.d^2 - q.b^2*q.e - q.c^3

def parameter (x : Input) : Option ℚ :=
  if x.sign = 0 then none else some (-x.cubic / x.sign^3)

def lift (u : TerminalQuartic.Label) (t : Option ℚ) : Label :=
  match u with
  | .pure => .pure
  | .triple => .triple
  | .double => if t = some 1 then .plus else .minus
  | .regular _ => .regular t

def classify (x : Input) : Option Label :=
  x.quartic.classify.map fun u ↦ lift u x.parameter

noncomputable def point (x : Input) : Point := tag x.r.cast x.s.cast

theorem cast_quartic (x : Input) : x.quartic.cast = x.point.form := by
  ext <;> simp [TerminalQuartic.Input.cast,quartic,point,tag,bracket,Row.cast]

theorem cast_sign (x : Input) : (x.sign : ℂ) = x.point.sign := by
  simp [point,tag,bracket,Row.cast,sign]

theorem cast_parameter (x : Input) : x.parameter.map Rat.cast = x.point.parameter := by
  have hj : (x.cubic : ℂ) = x.point.form.J := by
    rw [← cast_quartic]
    simp [cubic,Q.J,TerminalQuartic.Input.cast]
  simp only [parameter,Point.parameter,← hj,← cast_sign,Rat.cast_eq_zero]
  split <;> simp

theorem lift_vertex (u : TerminalQuartic.Label) (t : Option ℚ) :
    (lift u t).vertex = recover u.vertex (t.map Rat.cast) := by
  cases u <;> cases t <;> simp [lift,Label.vertex,recover,TerminalQuartic.Label.vertex]
  rename_i t
  have he : (t : ℂ) = 1 ↔ t = 1 := by exact_mod_cast Iff.rfl
  simp only [he]
  split_ifs <;> rfl

end Input

end FiniteHilbert.BinaryPencil
