import FiniteHilbert.SignedLabelsZ

/-!
# Clearing denominators by a weighted change of generators
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

def Label.weight : Label → ℂ
  | .regular (some t) => 2*t.den
  | _ => 1

def Label.monic (l : Label) :=
  l.vertex.start.unit.stretch l.weight 1

theorem Label.weight_ne (l : Label) : l.weight ≠ 0 := by
  rcases l with _|_|_|_|(_|t) <;> simp [weight]

theorem Label.monic_has (l : Label) : Has (diagram l.vertex).out.val l.monic :=
  (l.vertex.start_has.moves (.unit l.vertex.first)).moves (.stretch _ l.weight_ne one_ne_zero)

theorem Label.monic_a (l : Label) : l.monic.form.a = 1 := by
  simp [monic,Point.stretch,Point.unit]

theorem Label.matches (l : Label) : l.entries.matches l.monic := by
  rcases l with _|_|_|_|(_|t)
  all_goals try
    norm_num [Entries.matches,entries,monic,vertex,Vertex.start,Vertex.point,Point.shear,
      Q.shear,Point.stretch,weight,Point.unit]
  by_cases ht : t = 0
  · subst t
    norm_num [Entries.matches,entries,monic,vertex,Vertex.start,Vertex.point,Point.shear,
      Q.shear,Point.stretch,weight,Point.unit]
  have hz : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hd : (t.den : ℂ) ≠ 0 := by exact_mod_cast t.den_nz
  norm_num [Entries.matches,entries,monic,vertex,Vertex.start,Vertex.point,Point.stretch,
    weight,Point.unit,ht,hz]
  rw [Rat.cast_def]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

end FiniteHilbert.BinaryPencil
