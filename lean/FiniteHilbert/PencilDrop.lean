import FiniteHilbert.Heights
import FiniteHilbert.OrbitDimension

/-! A cover need not have codimension one, even at finite type. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert
open Fixed

variable {H : HF}

theorem pencil_drop (e : pencils.Vertex ≃o Classes H) :
    let p := e ∘ pencils.enum
    let large := fun i j ↦ Arrow (p i) (p j) ∧
      orbitDimension (p j) + 2 ≤ orbitDimension (p i) ∧
      Presentation.fiberDimension (p j) + 2 ≤ Presentation.fiberDimension (p i)
    large 3 5 ∨ large 5 7 := by
  let p := e ∘ pencils.enum
  have edge (i j : Fin 8) (h : j ∈ pencils.children i) : Arrow (p i) (p j) :=
    (apply_covBy_apply_iff e).mpr ((pencils.edge_iff _ _).mpr h)
  have h₇ := edge 3 5 (by decide)
  have h₈ := edge 5 7 (by decide)
  have h₅ := dimension_strictMono H (edge 3 4 (by decide)).lt
  have h₆ := dimension_strictMono H (edge 4 6 (by decide)).lt
  have h₆₈ := dimension_strictMono H (edge 6 7 (by decide)).lt
  have hd := Presentation.drop_eq (p 3) (p 5)
  have hd' := Presentation.drop_eq (p 5) (p 7)
  by_cases h : orbitDimension (p 5) + 2 ≤ orbitDimension (p 3)
  · exact Or.inl ⟨h₇,h,show Presentation.fiberDimension (p 5) + 2 ≤
      Presentation.fiberDimension (p 3) by omega⟩
  exact Or.inr ⟨h₈,show orbitDimension (p 7) + 2 ≤ orbitDimension (p 5) by omega,
    show Presentation.fiberDimension (p 7) + 2 ≤ Presentation.fiberDimension (p 5) by omega⟩

theorem pencil_large_cover (h : PencilFunction H) :
    ∃ a b : Classes H, Arrow a b ∧ orbitDimension b + 2 ≤ orbitDimension a ∧
      Presentation.fiberDimension b + 2 ≤ Presentation.fiberDimension a := by
  obtain ⟨e⟩ : Nonempty (pencils.Vertex ≃o Classes H) := by
    rcases h with rfl | rfl
    · exact ⟨Row.f9zero.iso⟩
    exact ⟨Row.f11a.iso⟩
  rcases pencil_drop e with h | h <;> exact ⟨_,_,h⟩

end FiniteHilbert
