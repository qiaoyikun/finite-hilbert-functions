import FiniteHilbert.PlanePanel
import FiniteHilbert.ExceptionalLevel

/-! Each nonmaximal dimension has at most two cubic classes. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.TernaryCubic

open Vertex
variable {H : HF} (P : Panel H) {S : Set (Classes H)} {n : ℕ}

include P

theorem Panel.orbit (v : Vertex) :
    orbitDimension (P.labels v) = rank v + offset H := by rw [orbit_shift,P.dim]

theorem Panel.maximal_dimension : maxFiber H = 8 := by
  apply le_antisymm
  · have h := P.terminal.maximum_le.trans (min_le_right _ _)
    rw [P.ambient] at h
    exact h
  have h := le_maxFiber (P.labels node)
  rw [P.dim] at h
  exact h

theorem Panel.is_top (v : Vertex) : P.labels v ∈ topLevel H ↔ rank v = 8 := by
  rw [Shape.top_iff_law,P.orbit,P.maximal_dimension,add_left_inj]

theorem Panel.single : Shape.exceptionalTop H = {P.labels node} := by
  ext a
  obtain ⟨v,rfl⟩ := P.labels.surjective a
  rw [Shape.exceptionalTop,Set.mem_diff,P.is_top,← Set.mem_compl_iff,P.eight]
  cases v <;> simp [singularSet,node,rank]

theorem Panel.width (hn : 2 ≤ n) : Shape.smallLevels H n := by
  intro x hx
  obtain ⟨v,rfl⟩ := P.labels.surjective x
  rw [P.is_top] at hx
  have ht : ∃ a b, {x : Classes H | orbitDimension x = orbitDimension (P.labels v)} ⊆
      ({P.labels a,P.labels b} : Set (Classes H)) := by
    let extra : Vertex → Vertex := fun w ↦ match w with
      | triangle => tangent
      | tangent => triangle
      | cusp => secant
      | secant => cusp
      | a => a
    refine ⟨v,extra v,?_⟩
    intro y
    obtain ⟨w,rfl⟩ := P.labels.surjective y
    simp only [Set.mem_setOf_eq,P.orbit,add_left_inj,Set.mem_insert_iff,Set.mem_singleton_iff,
      P.labels.injective.eq_iff]
    cases v <;> cases w <;> simp_all [rank,extra]
  obtain ⟨a,b,hab⟩ := ht
  apply (Set.ncard_le_ncard hab (Set.finite_singleton _ |>.insert _)).trans
  apply (Set.ncard_insert_le _ _).trans
  rwa [Set.ncard_singleton]

end FiniteHilbert.TernaryCubic
