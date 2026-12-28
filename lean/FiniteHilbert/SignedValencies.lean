import FiniteHilbert.SignedDimensions
import FiniteHilbert.TerminalBoundary
import FiniteHilbert.UniformValency
import FiniteHilbert.ArrowDimension

/-!
# Neighbours of a cubic pencil
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

open Moduli
open scoped ENat

theorem modality : ModalityExactly H 1 := shape.positive_exact (by decide)

theorem counts (v : Vertex) :
    valencies (diagram v) = ({w | edge w v}.encard,{w | edge v w}.encard) := by
  symm
  exact Prod.ext
    (ENat.card_congr (Equiv.subtypeEquiv diagram.toEquiv fun w ↦ (arrow_iff w v).symm))
    (ENat.card_congr (Equiv.subtypeEquiv diagram.toEquiv fun w ↦ (arrow_iff v w).symm))

theorem valencies_pure : valencies (diagram Vertex.pure) = (3,0) := by
  rw [counts,show {w | edge w Vertex.pure} = {triple,plus,minus} by
    ext w; cases w <;> simp [edge,below_iff,Below,level],
    show {w | edge Vertex.pure w} = ∅ by ext w; cases w <;> simp [edge,below_iff,Below,level],
    Set.encard_insert_of_notMem (by simp),Set.encard_pair (by simp),Set.encard_empty]
  rfl

theorem valencies_triple : valencies (diagram triple) = (⊤,1) := by
  rw [counts,show {w | edge w triple} = Set.range regular by
    ext w; cases w <;> simp [edge,below_iff,Below,level],
    show {w | edge triple w} = {Vertex.pure} by ext w; cases w <;> simp [edge,below_iff,Below,level]]
  exact Prod.ext (Set.encard_eq_top_iff.mpr
    ((Set.infinite_range_iff (show Function.Injective regular from fun _ _ h ↦
      regular.inj h)).mpr inferInstance)) (Set.encard_singleton _)

theorem valencies_plus : valencies (diagram plus) = (1,1) := by
  rw [counts,show {w | edge w plus} = {regular (some 1)} by
    ext w; cases w <;> simp [edge,below_iff,Below,level],
    show {w | edge plus w} = {Vertex.pure} by ext w; cases w <;> simp [edge,below_iff,Below,level]]
  exact Prod.ext (Set.encard_singleton _) (Set.encard_singleton _)

theorem valencies_minus : valencies (diagram minus) = (1,1) := by
  rw [counts,show {w | edge w minus} = {regular (some (-1))} by
    ext w; cases w <;> simp [edge,below_iff,Below,level],
    show {w | edge minus w} = {Vertex.pure} by ext w; cases w <;> simp [edge,below_iff,Below,level]]
  exact Prod.ext (Set.encard_singleton _) (Set.encard_singleton _)

def exceptional (t : Option ℂ) : Prop := t = some 1 ∨ t = some (-1)

theorem valencies_regular (t : Option ℂ) :
    valencies (diagram (regular t)) = (0,if exceptional t then 2 else 1) := by
  rw [counts,show {w | edge w (regular t)} = ∅ by ext w; cases w <;> simp [edge,below_iff,Below,level]]
  refine Prod.ext Set.encard_empty ?_
  by_cases he : exceptional t
  · rw [if_pos he]
    rcases he with rfl|rfl
    · rw [show {w | edge (regular (some 1)) w} = {triple,plus} by
        ext w; cases w <;> simp [edge,below_iff,Below,level,show (1 : ℂ) ≠ -1 by norm_num,
          show (-1 : ℂ) ≠ 1 by norm_num]]
      exact Set.encard_pair (by simp)
    rw [show {w | edge (regular (some (-1))) w} = {triple,minus} by
      ext w; cases w <;> simp [edge,below_iff,Below,level,show (1 : ℂ) ≠ -1 by norm_num,
          show (-1 : ℂ) ≠ 1 by norm_num]]
    exact Set.encard_pair (by simp)
  rw [if_neg he,show {w | edge (regular t) w} = {triple} by
    ext w; cases w <;> simp [edge,below_iff,Below,level,not_or.mp he]]
  exact Set.encard_singleton _

theorem targets_finite (a : Classes H) : Finite (Targets a) := by
  apply Set.Finite.to_subtype (s := {b | Arrow a b})
  refine (Set.toFinite {diagram Vertex.pure,diagram triple,diagram plus,diagram minus}).subset ?_
  intro b
  obtain ⟨v,rfl⟩ := diagram.surjective a
  obtain ⟨w,rfl⟩ := diagram.surjective b
  cases w <;> simp [covers]

theorem arrow_dimension : Parameters.arrowDimension H = natDim 1 := by
  refine (Parameters.arrow_dichotomy modality).resolve_right fun h ↦ ?_
  apply (Parameters.arrow_two_targets modality.2).mp h
  exact Set.finite_empty.subset fun a ha ↦
    ((not_finite_iff_infinite.mpr ha) (targets_finite a)).elim

end FiniteHilbert.BinaryPencil
