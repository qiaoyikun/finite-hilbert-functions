import FiniteHilbert.MarkPairs

/-! Without a distinguished multiplicity, four points come in equal pairs. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Marked

open scoped Classical
variable {d : ℕ} {u v : Vec d} {i j k l : Fin d}

def Partners (u : Vec d) : Prop :=
  ∀ i, ∃ j, u i ≠ u j ∧ mult u i = mult u j

theorem multiplicity_eq (h : u i = u j) : mult u i = mult u j := by
  unfold mult block
  rw [h]

theorem pair_remainder (hd : distinct u ≤ 4) (ht : Triple (u i) (u j) (u k))
    (hi : u i ≠ u l) (hj : u j ≠ u l) (hk : u k ≠ u l)
    (hp : Partners u) (hm : mult u i = mult u j) :
    mult u k = mult u l := by
  by_contra hn
  have h₁ : mult u k = mult u j := by
    obtain ⟨r,hr,he⟩ := hp k
    rcases four_points hd ht hi hj hk r with h|h|h|h
    · exact he.trans ((multiplicity_eq h).trans hm)
    · exact he.trans (multiplicity_eq h)
    · exact (hr h.symm).elim
    exact (hn (he.trans (multiplicity_eq h))).elim
  obtain ⟨r,hr,he⟩ := hp l
  apply hn
  rcases four_points hd ht hi hj hk r with h|h|h|h
  · exact h₁.trans (he.trans ((multiplicity_eq h).trans hm)).symm
  · exact h₁.trans (he.trans (multiplicity_eq h)).symm
  · exact (he.trans (multiplicity_eq h)).symm
  exact (hr h.symm).elim

theorem transitive_four (hd : distinct u ≤ 4) (hp : Partners u) (hm : mult u i = mult u j) :
    vector u i = vector u j := by
  by_cases hs : distinct u ≤ 3
  · exact transitive_three hs hm
  by_cases he : u i = u j
  · exact same_point he
  have h₁ : ({u i,u j} : Finset ℂ).card < (support u).card :=
    Finset.card_le_two.trans_lt (show 2 < distinct u by omega)
  obtain ⟨a,ha,ha'⟩ := Finset.exists_mem_notMem_of_card_lt_card h₁
  obtain ⟨k,rfl⟩ := mem_support.mp ha
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha'
  have ht : Triple (u i) (u j) (u k) := ⟨he,Ne.symm ha'.1,Ne.symm ha'.2⟩
  have h₂ : ({u i,u j,u k} : Finset ℂ).card < (support u).card :=
    Finset.card_le_three.trans_lt (lt_of_not_ge hs)
  obtain ⟨b,hb,hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card h₂
  obtain ⟨l,rfl⟩ := mem_support.mp hb
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hb'
  obtain ⟨hi,hj,hk⟩ := hb'
  exact exchange_pairs hd ht (Ne.symm hi) (Ne.symm hj) (Ne.symm hk) hm
    (pair_remainder hd ht (Ne.symm hi) (Ne.symm hj) (Ne.symm hk) hp hm)

end FiniteHilbert.BinaryForms.Marked
