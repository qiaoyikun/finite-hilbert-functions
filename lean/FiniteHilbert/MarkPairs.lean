import FiniteHilbert.MarkSwaps

/-! Simultaneous exchange of two disjoint pairs preserves the cross ratio. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Marked

open scoped Classical
variable {d : ℕ} {u v : Vec d} {i j k l : Fin d}

theorem four_points (hd : distinct u ≤ 4) (ht : Triple (u i) (u j) (u k))
    (hi : u i ≠ u l) (hj : u j ≠ u l) (hk : u k ≠ u l) (r : Fin d) :
    u r = u i ∨ u r = u j ∨ u r = u k ∨ u r = u l := by
  have he : {u i,u j,u k,u l} = support u := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,belongs]
    simpa [ht.1,ht.2.1,ht.2.2,hi,hj,hk,distinct] using hd
  have hr := belongs u r
  rw [← he] at hr
  simpa using hr

theorem exchange_pairs (hd : distinct u ≤ 4) (ht : Triple (u i) (u j) (u k))
    (hi : u i ≠ u l) (hj : u j ≠ u l) (hk : u k ≠ u l)
    (ha : mult u i = mult u j) (hb : mult u k = mult u l) :
    vector u i = vector u j := by
  let e := Equiv.swap (u k) (u l) ∘ Equiv.swap (u i) (u j)
  have h₁ : e (u i) = u j := by
    simp [e,Equiv.swap_apply_of_ne_of_ne ht.2.2 hj]
  have h₂ : e (u j) = u i := by simp [e,Equiv.swap_apply_of_ne_of_ne ht.2.1 hi]
  have h₃ : e (u k) = u l := by simp [e,Equiv.swap_apply_of_ne_of_ne ht.2.1.symm ht.2.2.symm]
  have h₄ : e (u l) = u k := by simp [e,Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
  have hx : e ∘ u ∈ images u := by
    have ht' : Triple (e (u i)) (e (u j)) (e (u k)) := by
      rw [h₁,h₂,h₃]
      exact ⟨ht.1.symm,hj,hi⟩
    apply images_of_cross ht (v := e ∘ u) ht'
    intro r
    simp only [Function.comp_apply,h₁,h₂,h₃]
    rcases four_points hd ht hi hj hk r with h|h|h|h <;>
      rw [h] <;> simp [h₁,h₂,h₃,h₄,Cross,num] <;> ring
  refine via_bag hx ?_ h₁
  change Finset.univ.val.map (e ∘ u) = bag u
  rw [← Multiset.map_map]
  change (bag u).map e = bag u
  unfold e
  rw [← Multiset.map_map,swap_bag ha,swap_bag hb]

end FiniteHilbert.BinaryForms.Marked
