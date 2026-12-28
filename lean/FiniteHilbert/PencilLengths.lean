import FiniteHilbert.Ranks
import FiniteHilbert.Fixed

/-! In the two pencil cases, even a fixed interval has
saturated chains of different lengths. -/

namespace FiniteHilbert.Fixed

private def shortPath (n : ℕ) : Fin 8 := [7,5,3,1,0][n]?.getD 0
private def longPath (n : ℕ) : Fin 8 := [7,6,4,2,1,0][n]?.getD 0

theorem pencils_four : HasLength pencils.Vertex 4 := by
  have h : ∀ i < 4, shortPath i ∈ pencils.children (shortPath (i+1)) := by decide
  exact ⟨pencils.enum ∘ shortPath,(show IsBot _ from pencils_bottom).isMin,
    (show IsTop _ from pencils_top).isMax,fun i hi ↦ (pencils.edge_iff _ _).mpr (h i hi)⟩

theorem pencils_five : HasLength pencils.Vertex 5 := by
  have h : ∀ i < 5, longPath i ∈ pencils.children (longPath (i+1)) := by decide
  exact ⟨pencils.enum ∘ longPath,(show IsBot _ from pencils_bottom).isMin,
    (show IsTop _ from pencils_top).isMax,fun i hi ↦ (pencils.edge_iff _ _).mpr (h i hi)⟩

private def lo : Fin 8 → ℕ := ![4,3,3,2,2,1,1,0]
private def hi : Fin 8 → ℕ := ![5,4,3,3,2,1,1,0]

theorem pencil_lengths (n : ℕ) : HasLength pencils.Vertex n ↔ n = 4 ∨ n = 5 := by
  constructor
  · rintro ⟨f,hb,ht,hf⟩
    have h : ∀ i j, j ∈ pencils.children i →
        lo i ≤ lo j + 1 ∧ hi j + 1 ≤ hi i := by decide
    have bounds (i : ℕ) (h' : i ≤ n) : lo (f i).idx ≤ i ∧ i ≤ hi (f i).idx := by
      induction i with
      | zero =>
        rw [← hb.eq_of_le (pencils_bottom _)]
        decide
      | succ i ih =>
        have := ih (by omega)
        have := h _ _ ((pencils.edge_iff _ _).mp (hf i h'))
        omega
    have h' := bounds n le_rfl
    rw [← ht.eq_of_ge (pencils_top _)] at h'
    change 4 ≤ n ∧ n ≤ 5 at h'
    omega
  rintro (rfl | rfl)
  · exact pencils_four
  exact pencils_five

theorem pencils_not_ranked : ¬Nonempty (GradeOrder ℕ pencils.Vertex) := by
  rintro ⟨g⟩
  have h (n : ℕ) (hn : HasLength pencils.Vertex n) :
      grade ℕ (pencils.enum 7) + n = grade ℕ (pencils.enum 0) := by
    obtain ⟨f,hb,ht,hf⟩ := hn
    rw [hb.eq_of_le (pencils_bottom _),ht.eq_of_ge (pencils_top _)]
    exact UnitSteps.of_grade.along hf
  have := h 4 pencils_four
  have := h 5 pencils_five
  omega

end FiniteHilbert.Fixed
