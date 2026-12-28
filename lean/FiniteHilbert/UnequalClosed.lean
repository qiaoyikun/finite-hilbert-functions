import FiniteHilbert.ClosedDimensions

/-! Two closed orbits of different dimensions on the same Hilbert locus. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Monomial
open Enumerate Calculator

private def firstSet : Finset (Word 3) := {0,{0},{1},{2},{0,2},{1,2},{2,2},{2,2,2}}
private def secondSet : Finset (Word 3) := {0,{0},{1},{2},{1,1},{1,2},{2,2},{2,2,2}}

private theorem exactly_two : diagrams [1,3,3,1] = {firstSet,secondSet} := by decide

private theorem pair {H : HF} {D E : Finset (Word (embDim H))} {p q : ℕ}
    (h : diagrams H = {D,E}) (hd : (obstructions D).card = p)
    (he : (obstructions E).card = q) (hne : p ≠ q) :
    ∃ a b : Closed H, a ≠ b ∧ (∀ c, c = a ∨ c = b) ∧
      dimensionsOf a.val = dimensionData H p ∧ dimensionsOf b.val = dimensionData H q := by
  let x : ↥(diagrams H) := ⟨D,by rw [h]; simp⟩
  let y : ↥(diagrams H) := ⟨E,by rw [h]; simp⟩
  have hx : (obstructions x.val).card = p := hd
  have hy : (obstructions y.val).card = q := he
  refine ⟨classify H x,classify H y,?_,?_,?_,?_⟩
  · intro he
    have he' := (classify H).injective he
    rw [he',hy] at hx
    exact hne hx.symm
  · intro c
    obtain ⟨t,rfl⟩ := (classify H).surjective c
    rcases t with ⟨t,ht⟩
    rw [h,Finset.mem_insert,Finset.mem_singleton] at ht
    exact ht.imp (fun h ↦ congrArg (classify H) (Subtype.ext h))
      (fun h ↦ congrArg (classify H) (Subtype.ext h))
  · rw [← dimensionData_spec _ (classify_dim x),hx]
  rw [← dimensionData_spec _ (classify_dim y),hy]

theorem unequal_closed :
    ∃ a b : Closed [1,3,3,1], a ≠ b ∧ (∀ c, c = a ∨ c = b) ∧
      dimensionsOf a.val = ⟨2,30,19⟩ ∧ dimensionsOf b.val = ⟨4,32,17⟩ :=
  pair (p := 2) (q := 4) exactly_two (by decide) (by decide) (by decide)

end FiniteHilbert.Monomial
