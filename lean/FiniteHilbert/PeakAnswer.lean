import FiniteHilbert.PeakLarge
import FiniteHilbert.PeakSmall

/-! Maxima for all lengths, with every function attaining either maximum. -/

open HilbertModality
namespace FiniteHilbert.Length.Maxima

def answer (k : Kind) (l : ℕ) : Result :=
  if l ≤ 6 then small k l else ⟨k.best l,k.leaders l⟩

variable (k : Kind) (l : ℕ) {H : HF}

theorem answer_bound (h : H ∈ functions l) :
    k.get (size H) ≤ (answer k l).maximum := by
  unfold answer
  split
  · exact (small_upper k (by assumption) h).1
  exact (upper k (by omega) h).1

theorem answer_exact (H : HF) :
    H ∈ (answer k l).winners ↔ H ∈ functions l ∧
      k.get (size H) = (answer k l).maximum := by
  unfold answer
  split
  · exact small_correct k (by assumption)
  exact large_correct k (by omega)

theorem answer_nodup : (answer k l).winners.Nodup := by
  unfold answer
  split
  · exact (small_list k (by assumption)).1
  exact large_nodup k l

theorem answer_length :
    (answer k l).forms.length =
      if l = 0 then 0 else if l = 3 ∨ Tie k l then 2 else 1 := by
  unfold answer
  split
  · rw [(small_list k (by assumption)).2]
    have ht : ¬Tie k l := fun h ↦ by have := h.2; omega
    simp [ht]
  rename_i hl
  simp [Kind.leaders,show l ≠ 0 by omega,show l ≠ 3 by omega]
  split <;> rfl

theorem maximum_eq :
    (answer k l).maximum = (functions l).sup (fun H ↦ k.get (size H)) := by
  refine le_antisymm ?_ (Finset.sup_le (fun H h ↦ answer_bound k l h))
  by_cases h : l = 0
  · subst l
    exact Nat.zero_le _
  have hn : (answer k l).winners ≠ [] := by
    have hl := answer_length k l
    intro he
    have he' := congrArg List.length he
    rw [Result.winners,List.length_map,List.length_nil] at he'
    split_ifs at hl <;> omega
  obtain ⟨G,hg⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨hm,he⟩ := (answer_exact k l G).mp hg
  rw [← he]
  exact Finset.le_sup (f := fun G ↦ k.get (size G)) hm

theorem winner_iff (H : HF) :
    H ∈ (answer k l).winners ↔ H ∈ functions l ∧
      ∀ G ∈ functions l, k.get (size G) ≤ k.get (size H) := by
  rw [answer_exact]
  refine and_congr_right fun h ↦ ⟨?_,?_⟩
  · intro he G hg
    rw [he]
    exact answer_bound k l hg
  intro ha
  refine le_antisymm (answer_bound k l h) ?_
  rw [maximum_eq]
  exact Finset.sup_le ha

theorem class_maximum :
    (answer .classes l).maximum = (functions l).sup (fun H ↦ Nat.card (Classes H)) :=
  maximum_eq .classes l

theorem cover_maximum :
    (answer .covers l).maximum = (functions l).sup (fun H ↦ coverCount (Classes H)) :=
  maximum_eq .covers l

theorem eventual (hl : 89 ≤ l) :
    (answer k l).forms = [Family.grid.form l] ∧
      (answer k l).maximum = k.get (gridSize (widthIndex l)) := by
  have hs : k.pick l = .grid := by
    have ha : k.early ≤ 22 := by cases k <;> decide
    have hb : k.late ≤ 88 := by cases k <;> decide
    rw [Kind.pick,if_neg (fun h ↦ by have := h.2; omega),if_neg (by omega)]
  have hn : ¬Tie k l := fun h ↦ by have := h.2; omega
  simp only [answer,if_neg (show ¬l ≤ 6 by omega),Kind.leaders,if_neg hn,hs,Kind.best]
  exact ⟨trivial,rfl⟩

end FiniteHilbert.Length.Maxima
