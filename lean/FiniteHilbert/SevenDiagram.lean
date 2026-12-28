import FiniteHilbert.SevenArcs

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

theorem short_full (B : FrameAt 0) (β) (h : β ∈ HilbertModality.X (F 0)) :
    ∃ i, β ∈ lawOrbit (table B (short i)) := by
  obtain ⟨i,hi,h'⟩ := cover B (by decide) _ h
  obtain ⟨j,rfl⟩ := short_range i (hi rfl)
  exact ⟨j,h'⟩

theorem short_step (B : FrameAt 0) (i j : Fin 13) (h : j ∈ Fixed.f7short.children i) :
    Degenerates (table B (short i)) (table B (short j)) := by
  have hh : ∀ i j, j ∈ Fixed.f7short.children i →
      short j ∈ Fixed.f7long.children (short i) := by decide
  have hn : ∀ i, short i ≠ 11 := by decide
  exact step B (by decide) _ _ (fun _ ↦ hn i) (hh i j h)

def shortDiagram : Fixed.f7short.Vertex ≃o Classes (F 0) :=
  let B := (basis 0).some
  Fixed.f7short.diagram (fun i ↦ table B (short i))
    (fun _ ↦ mem B (by decide) (valid_rep _)) (short_full B) (short_step B) (necessary_short B rfl)

def longDiagram (s : ℕ) (he : 7 ≤ s+5) : Fixed.f7long.Vertex ≃o Classes (F s) :=
  let B := (basis s).some
  have hs : s+5 ≠ 6 := by omega
  Fixed.f7long.diagram (table B) (fun _ ↦ mem B hs (valid_rep _))
    (fun β h ↦ (cover B hs β h).imp fun _ h ↦ h.2)
    (fun i j ↦ step B hs i j (by omega)) (necessary_long B he)

end FiniteHilbert.Seven
