import FiniteHilbert.ForgetSign

/-!
# The involution changing the sign of the middle invariant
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

def Point.reverse (p : Point) : Point := ⟨p.form,-p.sign⟩

def Vertex.reverse : Vertex → Vertex
  | plus => minus
  | minus => plus
  | regular t => regular (t.map Neg.neg)
  | w => w

@[simp] theorem Vertex.involution (v : Vertex) : v.reverse.reverse = v := by
  rcases v with _|_|_|_|(_|t) <;> simp [reverse]

theorem Moves.reverse (hm : Moves p q) : Moves p.reverse q.reverse := by
  induction hm with
  | refl _ => exact .refl _
  | swap _ => exact .swap _
  | shear _ s => exact .shear _ s
  | @stretch p s l hs hl =>
    have he : (p.stretch s l).reverse = p.reverse.stretch s l := by
      simp [Point.reverse,Point.stretch]
    rw [he]
    exact .stretch _ hs hl
  | trans _ _ ih jh => exact ih.trans jh

theorem Vertex.reverse_point (v : Vertex) : Moves v.point.reverse v.reverse.point := by
  have hm (p : Point) := Moves.stretch p (s := 1) (l := -1) one_ne_zero (by norm_num)
  rcases v with _|_|_|_|(_|t)
  · simpa [point,reverse,Point.reverse] using Moves.refl Vertex.pure.point
  · simpa [point,reverse,Point.reverse] using Moves.refl triple.point
  · simpa [point,reverse,Point.reverse,Point.stretch] using hm plus.point.reverse
  · simpa [point,reverse,Point.reverse,Point.stretch] using hm minus.point.reverse
  · simpa [point,reverse,Point.reverse] using Moves.refl (regular none).point
  have h := Moves.stretch (regular (some t)).point.reverse (s := -1) (l := -1)
    (by norm_num) (by norm_num)
  simpa [point,reverse,Point.reverse,Point.stretch,show (-1 : ℂ)^3 = -1 by norm_num] using h

theorem reverse_mono : Monotone Vertex.reverse := by
  intro v w h
  rcases below_iff.mp h with rfl|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [below_iff,Below,Vertex.reverse]

def reverse : Vertex ≃o Vertex where
  toFun := Vertex.reverse
  invFun := Vertex.reverse
  left_inv := Vertex.involution
  right_inv := Vertex.involution
  map_rel_iff' := ⟨fun h ↦ by simpa using reverse_mono h,fun h ↦ reverse_mono h⟩

def involution : Classes H ≃o Classes H := (diagram.symm.trans reverse).trans diagram

@[simp] theorem involution_diagram (v : Vertex) : involution (diagram v) = diagram v.reverse := by
  simp [involution,reverse]

theorem twice : Function.Involutive involution := by
  intro X
  obtain ⟨v,rfl⟩ := diagram.surjective X
  simp

theorem involution_has (h : Has X.out.val p) : Has (involution X).out.val p.reverse := by
  obtain ⟨v,hm⟩ := normalize (h.valid X.out.property)
  have he : X = diagram v := (v.eq_iff X).mpr (h.moves hm)
  rw [he,involution_diagram]
  exact (diagram_has v.reverse).moves (hm.reverse.trans v.reverse_point).symm

end FiniteHilbert.BinaryPencil
