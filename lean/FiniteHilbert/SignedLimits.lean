import FiniteHilbert.SignedCurves
import FiniteHilbert.PencilRoot

/-!
# Explicit arcs to the pure and triple vertices
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

theorem pure_below (X : Classes H) : Vertex.pure.algebra ≤ X := by
  obtain ⟨p,hp,hv⟩ := exists_point X.out.property
  obtain ⟨s,hs⟩ := TerminalQuartic.nonzero_chart hv.1
  let q := (p.shear s).unit
  have hq : Has X.out.val q := (hp.moves (.shear p s)).moves (.unit hs)
  have hf : Curve (fun t ↦ q.stretch t 1) := by
    simp only [Point.stretch,mul_one]
    exact ⟨⟨.const _,(ScalarCurve.const _).mul .param,(ScalarCurve.const _).mul (ScalarCurve.param.pow 2),
      (ScalarCurve.const _).mul (ScalarCurve.param.pow 3),(ScalarCurve.const _).mul (ScalarCurve.param.pow 4)⟩,
      (ScalarCurve.const _).mul (ScalarCurve.param.pow 2)⟩
  apply hf.specializes (fun t ht ↦ hq.moves (.stretch _ ht one_ne_zero))
  simpa [q,Point.unit,Point.stretch,Vertex.point] using Vertex.pure.has

theorem triple_finite (r : ℂ) : triple.algebra ≤ (regular (some r)).algebra := by
  let F (t : ℂ) : Point := ⟨⟨r*t^3,(-3/4)*t^2,0,1,0⟩,t⟩
  have hf : Curve F := ⟨⟨(ScalarCurve.const r).mul (ScalarCurve.param.pow 3),
    (ScalarCurve.const _).mul (ScalarCurve.param.pow 2),.const _,.const _,.const _⟩,.param⟩
  apply hf.specializes _ (by simpa [F,Vertex.point] using triple.has)
  intro t ht
  have he : F t = (regular (some r)).point.stretch t⁻¹ (t^3) := by
    ext <;> simp [F,Point.stretch,Vertex.point] <;> field_simp <;> ring
  rw [he]
  exact (regular (some r)).has.moves (.stretch _ (inv_ne_zero ht) (pow_ne_zero 3 ht))

theorem triple_below (s : Option ℂ) : triple.algebra ≤ (regular s).algebra := by
  cases s with
  | some r => exact triple_finite r
  | none =>
    let F (t : ℂ) : Point := ⟨⟨t^3,0,0,1,0⟩,0⟩
    have hf : Curve F := ⟨⟨ScalarCurve.param.pow 3,.const _,.const _,.const _,.const _⟩,.const _⟩
    apply hf.specializes _ (by simpa [F,Vertex.point] using triple.has)
    intro t ht
    have he : F t = (regular none).point.stretch t⁻¹ (t^3) := by
      ext <;> simp [F,Point.stretch,Vertex.point]
      field_simp
    rw [he]
    exact (regular none).has.moves (.stretch _ (inv_ne_zero ht) (pow_ne_zero 3 ht))

end FiniteHilbert.BinaryPencil
