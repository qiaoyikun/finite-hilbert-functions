import FiniteHilbert.WeightProfile

/-! Sum multiplicities over the support without choosing an
ordering. Cutting out one point for each required label separates
its contribution from that of the points left over. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}

def weightAt (u : Vec d) (z : ℂ) := (Finset.univ.filter fun i ↦ u i = z).card

theorem weightAt_eq (u : Vec d) (i : Fin d) : weightAt u (u i) = mult u i := rfl

theorem weightAt_pos (hz : z ∈ support u) : 1 ≤ weightAt u z := by
  obtain ⟨i,rfl⟩ := mem_support.mp hz
  exact mult_pos u i

theorem weightAt_sum (u : Vec d) : ∑ z ∈ support u, weightAt u z = d := by
  unfold weightAt
  rw [Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_true_of_mem (fun i _ ↦ belongs u i),Finset.card_univ,Fintype.card_fin]

theorem marks_filter (u : Vec d) (P : ℕ → Prop) :
    Marked.marks u P = (support u).filter fun z ↦ P (weightAt u z) := by
  ext z
  rw [Marked.mem_marks,Finset.mem_filter,mem_support]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,hi⟩
  rintro ⟨⟨i,rfl⟩,hi⟩
  exact ⟨i,hi,rfl⟩

theorem weightCount_sum (u : Vec d) (m : ℕ) :
    weightCount u m = ∑ z ∈ support u, if weightAt u z = m then 1 else 0 := by
  rw [weightCount,marks_filter,Finset.sum_boole,Nat.cast_id]
  congr 1
  ext x
  simp

theorem weightAt_le (hz : z ∈ support u) : weightAt u z ≤ d := by
  obtain ⟨i,rfl⟩ := mem_support.mp hz
  exact mult_le u i

theorem marks_total (u : Vec d) (P : ℕ → Prop) :
    (∑ z ∈ Marked.marks u P, weightAt u z) ≤ d := by
  rw [marks_filter]
  apply le_trans _ (weightAt_sum u).le
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end FiniteHilbert.BinaryForms
