import FiniteHilbert.GlueRigid
import FiniteHilbert.Layers

/-!
# No extra symmetries arise in the repeated layers of F10

Of the two children of the top, the horizontal one has three
children while the vertical one has two. The latter therefore
determines the whole lower interval intrinsically.
-/

noncomputable section
namespace FiniteHilbert.Symmetry
open Glue Ternary Fixed

theorem body_single (u : body.Vertex) (h : u ⋖ body.enum 0) : u = body.enum 1 := by
  apply body.enum.symm.injective
  have ht : ∀ i ∈ body.children 0, i = (1 : Fin 6) := by decide
  exact ht u.idx ((body.edge_iff _ _).mp h)

theorem body_branches {Q : Type} [PartialOrder Q] (f : Link body.Vertex Q) :
    ¬TwoOrFewer (upper (body.enum 1) : Glue f) := by
  have h₁ : body.enum 2 ⋖ body.enum 1 := (body.edge_iff _ _).mpr (by decide)
  have h₂ : body.enum 3 ⋖ body.enum 1 := (body.edge_iff _ _).mpr (by decide)
  apply three_children (upper_cov.mpr h₁) (upper_cov.mpr h₂)
    (cross_cov.mpr (show f.send (body.enum 1) = _ from rfl))
  · exact fun h ↦ (by decide : (2 : Fin 6) ≠ 3) (body.enum.injective (upper.inj h))
  · nofun
  · nofun

theorem terminal_two : TwoOrFewer (terminal.enum 0) := by
  have hc : ∀ i ∈ terminal.children 0, i = 1 ∨ i = 2 := by decide
  refine ⟨terminal.enum 1, terminal.enum 2, fun x hx ↦ ?_⟩
  exact (hc _ ((terminal.edge_iff _ _).mp hx)).imp
    (fun h ↦ terminal.enum.symm.injective h) (fun h ↦ terminal.enum.symm.injective h)

theorem terminal_match : Function.Injective lastStep.send := by
  have h : ∀ i j, lastIndex i = lastIndex j → i = j := by decide
  intro x y he
  exact body.enum.symm.injective (h _ _ (terminal.enum.injective he))

theorem layers_two (m : ℕ) : TwoOrFewer ((layers m).first.send (body.enum 0)) := by
  cases m
  · exact two_top lastStep body_single
  · rename_i m
    exact two_top (layers m).first body_single

theorem layers_match (m : ℕ) : Function.Injective (layers m).first.send := by
  cases m <;> intro x y h <;> exact upper.inj h

theorem rigid_layers_of_terminal (h : Rigid terminal.Vertex) (m : ℕ) :
    Rigid (layers m).V := by
  induction m with
  | zero =>
    exact fixed_lower body_top body_single (body_branches lastStep)
      terminal_two terminal_top terminal_match h
  | succ m ih =>
    exact fixed_lower body_top body_single (body_branches (layers m).first)
      (layers_two m) (layers m).top (layers_match m) ih

end FiniteHilbert.Symmetry
