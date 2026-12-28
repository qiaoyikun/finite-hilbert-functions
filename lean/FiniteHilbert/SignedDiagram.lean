import FiniteHilbert.SignedBranches
import FiniteHilbert.SignedSpecialization
import FiniteHilbert.PencilNormal

/-!
# All binary cubic pencils and their specialization order
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

theorem surjective : Function.Surjective Vertex.algebra := by
  intro X
  obtain ⟨p,hp,hv⟩ := exists_point X.out.property
  obtain ⟨v,hm⟩ := normalize hv
  exact ⟨v,((v.eq_iff X).mpr (hp.moves hm)).symm⟩

theorem compare_iff : w.algebra ≤ v.algebra ↔ w ≤ v := by
  refine ⟨reflect_order,fun h ↦ ?_⟩
  rcases below_iff.mp h with rfl|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact le_rfl
  · exact pure_below _
  · exact triple_below _
  · exact plus_below
  · exact minus_below

def diagram : Vertex ≃o Classes H where
  toEquiv := Equiv.ofBijective Vertex.algebra ⟨injective,surjective⟩
  map_rel_iff' := compare_iff

theorem diagram_has (v : Vertex) : Has (diagram v).out.val v.point := v.has

theorem arrow_iff (v w : Vertex) : Arrow (diagram v) (diagram w) ↔ edge v w :=
  (apply_covBy_apply_iff diagram).trans edge_iff.symm

theorem covers :
    Arrow (diagram v) (diagram w) ↔
      (w = .pure ∧ (v = triple ∨ v = plus ∨ v = minus)) ∨
      (w = triple ∧ ∃ t, v = regular t) ∨
      (w = plus ∧ v = regular (some 1)) ∨
      (w = minus ∧ v = regular (some (-1))) := by
  rw [arrow_iff]
  cases v <;> cases w <;> simp [edge,below_iff,Below,level]

end FiniteHilbert.BinaryPencil
