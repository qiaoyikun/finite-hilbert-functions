import FiniteHilbert.QuarticHasse
import FiniteHilbert.UniformValency
import FiniteHilbert.ArrowDimension

/-!
# Neighbours and the dimension of the quartic arrow set
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
open scoped ENat
namespace FiniteHilbert.TerminalQuartic

open Vertex

theorem infinite_classes : Infinite (Classes H) :=
  Infinite.of_injective (fun z : ℂ ↦ diagram (regular (some z))) fun _ _ h ↦
    Option.some.inj (regular.inj (diagram.injective h))

theorem modality : ModalityExactly H 1 :=
  ⟨by
    rw [← Parameters.code_modality,Parameters.positive_dimension_iff
      (Parameters.code_range H),Set.infinite_range_iff Parameters.code_injective]
    exact infinite_classes,
    Binary.Lifting.short⟩

theorem counts (v : Vertex) :
    valencies (diagram v) = ({w | edge w v}.encard,{w | edge v w}.encard) := by
  symm
  exact Prod.ext
    (ENat.card_congr (Equiv.subtypeEquiv diagram.toEquiv fun w ↦ (arrow_iff w v).symm))
    (ENat.card_congr (Equiv.subtypeEquiv diagram.toEquiv fun w ↦ (arrow_iff v w).symm))

theorem valencies_pure : valencies (diagram Vertex.pure) = (2,0) := by
  rw [counts,show {w | edge w Vertex.pure} = {triple,double} by
    ext w; cases w <;> simp [edge],
    show {w | edge Vertex.pure w} = ∅ by ext w; cases w <;> simp [edge]]
  exact Prod.ext (Set.encard_pair (by simp)) Set.encard_empty

theorem valencies_triple : valencies (diagram triple) = (⊤,1) := by
  rw [counts,show {w | edge w triple} = Set.range regular by
    ext w; cases w <;> simp [edge],
    show {w | edge triple w} = {Vertex.pure} by ext w; cases w <;> simp [edge]]
  exact Prod.ext (Set.encard_eq_top_iff.mpr
    ((Set.infinite_range_iff (show Function.Injective regular from fun _ _ h ↦
      regular.inj h)).mpr inferInstance)) (Set.encard_singleton _)

theorem valencies_double : valencies (diagram double) = (1,1) := by
  rw [counts,show {w | edge w double} = {regular (some special)} by
    ext w; cases w <;> simp [edge],
    show {w | edge double w} = {Vertex.pure} by ext w; cases w <;> simp [edge]]
  exact Prod.ext (Set.encard_singleton _) (Set.encard_singleton _)

open Classical in
theorem valencies_regular (t : Option ℂ) :
    valencies (diagram (regular t)) = (0,if t = some special then 2 else 1) := by
  rw [counts,show {w | edge w (regular t)} = ∅ by ext w; cases w <;> simp [edge]]
  refine Prod.ext Set.encard_empty ?_
  by_cases he : t = some special
  · rw [if_pos he,show {w | edge (regular t) w} = {triple,double} by
      ext w; cases w <;> simp [edge,he]]
    exact Set.encard_pair (by simp)
  rw [if_neg he,show {w | edge (regular t) w} = {triple} by
    ext w; cases w <;> simp [edge,he]]
  exact Set.encard_singleton _

theorem targets_finite (a : Classes H) : Finite (Targets a) := by
  apply Set.Finite.to_subtype (s := {b | Arrow a b})
  refine (Set.toFinite {diagram Vertex.pure,diagram triple,diagram double}).subset ?_
  intro b
  obtain ⟨v,rfl⟩ := diagram.surjective a
  obtain ⟨w,rfl⟩ := diagram.surjective b
  cases w <;> simp [arrow_iff,edge]

theorem arrow_dimension : Parameters.arrowDimension H = natDim 1 := by
  refine (Parameters.arrow_dichotomy modality).resolve_right fun h ↦ ?_
  apply (Parameters.arrow_two_targets modality.2).mp h
  exact Set.finite_empty.subset fun a ha ↦
    ((not_finite_iff_infinite.mpr ha) (targets_finite a)).elim

end FiniteHilbert.TerminalQuartic
