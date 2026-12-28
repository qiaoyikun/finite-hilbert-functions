import FiniteHilbert.Realization

/-! Recognizing an orbit diagram by its edges and necessary tests. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.SmallOrder

variable {H : HF} {n : ℕ} (D : SmallOrder n)
    (r : Fin n → Law (radicalDim H))

theorem down (step : ∀ i j, j ∈ D.children i → Degenerates (r i) (r j))
    (a b : D.Vertex) (h : b ≤ a) : Degenerates (r a.idx) (r b.idx) := by
  have hp := (reach_iff a b).mpr h
  clear h
  induction hp with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans (step _ _ ((D.edge_iff _ _).mp h))

def diagram (mem : ∀ i, r i ∈ X H)
    (full : ∀ β ∈ X H, ∃ i, β ∈ lawOrbit (r i))
    (step : ∀ i j, j ∈ D.children i → Degenerates (r i) (r j))
    (necessary : ∀ i j, Degenerates (r i) (r j) → j = i ∨ j ∈ D.below i) :
    D.Vertex ≃o Classes H := by
  apply labelIso (fun i ↦ ⟨r i.idx,mem _⟩)
  · intro β
    obtain ⟨i,hi⟩ := full _ β.property
    exact ⟨D.enum i,hi⟩
  exact fun a b ↦ ⟨necessary _ _,D.down r step a b⟩

end FiniteHilbert.SmallOrder
