import FiniteHilbert.SharpCut

/-! A single variable controls the standard words in every degree. -/

open HilbertModality
namespace FiniteHilbert.Monomial.Sharp.Side
open Flags

variable (s : Side) {n : ℕ} (hn : 2 ≤ n) {D : Finset (Word n)}
  {i j : Fin n} {u v : Word n}

/-- Count letters outside the final segment. -/
def cost (s : Side) (hn : 2 ≤ n) (w : Word n) : ℕ :=
  match s with
  | .first => w.count (lo hn)
  | .last => w.card - w.count (hi hn)

theorem cost_zero : s.cost hn 0 = 0 := by cases s <;> simp [cost]

theorem cost_add (u v : Word n) :
    s.cost hn (u+v) = s.cost hn u + s.cost hn v := by
  cases s
  · exact Multiset.count_add _ _ _
  simp only [cost,Multiset.card_add,Multiset.count_add]
  have := Multiset.count_le_card (hi hn) u
  have := Multiset.count_le_card (hi hn) v
  omega

theorem cost_bound (u : Word n) : s.cost hn u ≤ u.card := by
  cases s
  · exact Multiset.count_le_card _ _
  exact Nat.sub_le _ _

theorem letter (i : Fin n) :
    s.cost hn {i} = if i ∈ s.allowed hn then 0 else 1 := by
  cases s <;> simp [cost,allowed,Multiset.count_singleton,eq_comm (a := i)]
  split <;> rfl

theorem letter_bound (i : Fin n) : s.cost hn {i} ≤ 1 := by
  rw [letter]
  split <;> decide

theorem letter_antitone {i j : Fin n} (hij : i < j) :
    s.cost hn {j} ≤ s.cost hn {i} := by
  have hj : j ≠ lo hn := (ne_of_gt (show lo hn < j from
    lt_of_le_of_lt (show (lo hn).val ≤ i.val from Nat.zero_le _) hij))
  have hi' : i ≠ hi hn := ne_of_lt (lt_of_lt_of_le hij (show j.val ≤ n-1 by omega))
  cases s <;> simp [letter,allowed,hj,hi']
  split <;> decide

theorem cost_lo : s.cost hn {lo hn} = 1 := by
  have h : lo hn ≠ hi hn := by simp [lo,hi,Fin.ext_iff]; omega
  cases s <;> simp [letter,allowed,h]

theorem cost_hi : s.cost hn {hi hn} = 0 := by
  have h : hi hn ≠ lo hn := by simp [lo,hi,Fin.ext_iff]; omega
  cases s <;> simp [letter,allowed,h]

theorem exists_word {a b : ℕ} (hb : b ≤ a) : ∃ w : Word n, w.card = a ∧ s.cost hn w = b := by
  induction a generalizing b with
  | zero =>
    obtain rfl : b = 0 := by omega
    exact ⟨0,rfl,s.cost_zero hn⟩
  | succ a ih =>
    by_cases h : b = 0
    · obtain ⟨w,hw,hc⟩ := ih (show b ≤ a by omega)
      exact ⟨{hi hn}+w,by rw [Multiset.card_add,Multiset.card_singleton,hw,add_comm],
        by rw [cost_add,cost_hi,hc,zero_add]⟩
    obtain ⟨w,hw,hc⟩ := ih (show b-1 ≤ a by omega)
    exact ⟨{lo hn}+w,by rw [Multiset.card_add,Multiset.card_singleton,hw,add_comm],
      by rw [cost_add,cost_lo,hc]; omega⟩

theorem split_positive (hu : 0 < s.cost hn u) :
    ∃ i w, u = {i}+w ∧ s.cost hn {i} = 1 := by
  induction u using Multiset.induction_on with
  | empty => rw [cost_zero] at hu; omega
  | cons i w ih =>
    rw [← Multiset.singleton_add] at hu ⊢
    rw [cost_add] at hu
    by_cases h : s.cost hn {i} = 1
    · exact ⟨_,_,rfl,h⟩
    obtain ⟨j,v,rfl,hv⟩ := ih (by have := s.letter_bound hn i; omega)
    exact ⟨j,{i}+v,add_left_comm _ _ _,hv⟩

theorem raises (h : obstructions D ⊆ rectangle (s.allowed hn))
    (hd : ∀ u v, u+v ∈ D → v ∈ D)
    (hc : s.cost hn {j} ≤ s.cost hn {i}) : Raises D {i} {j} := by
  refine ⟨rfl,?_⟩
  intro t ht
  by_contra h'
  obtain ⟨hj,hi⟩ := (rectangle_single _ _ _).mp
    (h (obstruction_of hd (Multiset.singleton_ne_zero i) h' ht))
  rw [letter,letter,if_neg hj,if_pos hi] at hc
  omega

theorem split_nonempty (hu : 0 < u.card) : ∃ (i : Fin n) (w : Word n), u = {i}+w := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hu)
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem hi
  exact ⟨i,w,(Multiset.singleton_add _ _).symm⟩

theorem raises_words (h : obstructions D ⊆ rectangle (s.allowed hn))
    (hd : ∀ u v, u+v ∈ D → v ∈ D) (he : u.card = v.card)
    (hc : s.cost hn v ≤ s.cost hn u) : Raises D u v := by
  induction hdeg : v.card generalizing u v with
  | zero =>
    obtain rfl := Multiset.card_eq_zero.mp hdeg
    obtain rfl := Multiset.card_eq_zero.mp he
    exact ⟨rfl,fun _ ↦ id⟩
  | succ k ih =>
    by_cases hv : 0 < s.cost hn v
    · obtain ⟨j,z,rfl,hj⟩ := s.split_positive hn hv
      obtain ⟨i,w,rfl,hi⟩ := s.split_positive hn (hv.trans_le hc)
      simp only [Multiset.card_add,Multiset.card_singleton] at he hdeg
      simp only [cost_add,hj,hi] at hc
      exact (s.raises hn h hd (i := i) (j := j) (by omega)).add
        (ih (by omega) (by omega) (by omega))
    obtain ⟨j,z,rfl⟩ := split_nonempty (u := v) (by omega)
    obtain ⟨i,w,rfl⟩ := split_nonempty (u := u) (by omega)
    simp only [Multiset.card_add,Multiset.card_singleton] at he hdeg
    rw [cost_add] at hv
    exact (s.raises hn h hd (i := i) (j := j) (by omega)).add
      (ih (by omega) (by omega) (by omega))

theorem initial (h : obstructions D ⊆ rectangle (s.allowed hn))
    (hd : ∀ u v, u+v ∈ D → v ∈ D) (hu : u ∈ D) (he : u.card = v.card)
    (hc : s.cost hn v ≤ s.cost hn u) : v ∈ D := by
  simpa only [add_zero] using (s.raises_words hn h hd he hc).2 0 (by simpa using hu)

theorem no_higher (h : obstructions D ⊆ rectangle (s.allowed hn))
    (hd : ∀ u v, u+v ∈ D → v ∈ D) (hu : 2 ≤ u.card) (huv : u+v ∈ D)
    (i : Fin n) : {i}+v ∈ D := by
  by_contra hi
  have hb := h (obstruction_of hd (Multiset.card_pos.mp (by omega : 0 < u.card)) hi huv)
  obtain ⟨⟨j,k⟩,_,he⟩ := Finset.mem_image.mp hb
  have he' : ({k} : Word n) = u := (Prod.mk.inj he).2
  rw [← he',Multiset.card_singleton] at hu
  omega

end FiniteHilbert.Monomial.Sharp.Side
