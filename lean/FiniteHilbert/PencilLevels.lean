import FiniteHilbert.SignedDimensions

/-! The three dimension levels of the cubic pencil. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryPencil

open Vertex
variable {S : Set (Classes H)} {n : ℕ} {x : Classes H}

theorem orbit (v : Vertex) : orbitDimension (diagram v) = 36 + level v :=
  (law_dimensions v).1

theorem is_middle : orbitDimension x = 37 ↔
    x = diagram triple ∨ x = diagram plus ∨ x = diagram minus := by
  obtain ⟨v,rfl⟩ := diagram.surjective x
  cases v <;> simp [orbit,level]

theorem is_high : orbitDimension x = 38 ↔ ∃ t, x = diagram (regular t) := by
  obtain ⟨v,rfl⟩ := diagram.surjective x
  cases v <;> simp [orbit,level]

theorem is_low : orbitDimension x = 36 ↔ x = diagram Vertex.pure := by
  obtain ⟨v,rfl⟩ := diagram.surjective x
  cases v <;> simp [orbit,level]

theorem above_plus :
    diagram plus < x ↔ x = diagram (regular (some 1)) := by
  obtain ⟨v,rfl⟩ := diagram.surjective x
  cases v <;> simp [lt_iff_le_and_ne,below_iff,Below]

theorem above_minus :
    diagram minus < x ↔ x = diagram (regular (some (-1))) := by
  obtain ⟨v,rfl⟩ := diagram.surjective x
  cases v <;> simp [lt_iff_le_and_ne,below_iff,Below]

theorem above_triple (t : Option ℂ) : diagram triple < diagram (regular t) := by
  simp [lt_iff_le_and_ne,below_iff,Below]

theorem not_both (h : diagram plus < x) (h' : diagram minus < x) : False := by
  have he := diagram.injective ((above_plus.mp h).symm.trans (above_minus.mp h'))
  norm_num at he

theorem middle_moves (x : Classes H) (hx : orbitDimension x = 37) : ∃ y, x < y := by
  rcases is_middle.mp hx with rfl|rfl|rfl
  · exact ⟨_,above_triple none⟩
  · exact ⟨_,above_plus.mpr rfl⟩
  exact ⟨_,above_minus.mpr rfl⟩

end FiniteHilbert.BinaryPencil
