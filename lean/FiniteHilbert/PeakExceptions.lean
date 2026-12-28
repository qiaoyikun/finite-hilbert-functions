import FiniteHilbert.PeakAnswer

/-! Where maximizing the number of classes and maximizing the number
of immediate degenerations give different answers. -/

open HilbertModality
namespace FiniteHilbert.Length.Maxima

noncomputable def maximizers (k : Kind) (l : ℕ) : Finset HF :=
  (functions l).filter fun H ↦ k.get (size H) = (functions l).sup (fun G ↦ k.get (size G))

theorem mem_maximizers (k : Kind) (l : ℕ) (H : HF) :
    H ∈ maximizers k l ↔ H ∈ (answer k l).winners := by
  rw [maximizers,Finset.mem_filter,← maximum_eq,answer_exact]

theorem count_maximizers (k : Kind) (l : ℕ) :
    (maximizers k l).card = if l = 0 then 0 else if l = 3 ∨ Tie k l then 2 else 1 := by
  have he : maximizers k l = (answer k l).winners.toFinset := by
    ext H
    rw [mem_maximizers,List.mem_toFinset]
  rw [he,List.toFinset_card_of_nodup (answer_nodup _ _),Result.winners,List.length_map,
    answer_length]

variable {l : ℕ}

theorem same (h₁ : l ≠ 19) (h₂ : l ≠ 21) (h₃ : l ≠ 86) (h₄ : l ≠ 88) :
    maximizers .classes l = maximizers .covers l := by
  have h : (answer .classes l).forms = (answer .covers l).forms := by
    by_cases hl : l ≤ 6
    · interval_cases l <;> rfl
    have he : Kind.classes.pick l = Kind.covers.pick l := by
      simp only [Kind.pick,Kind.early,Kind.late,Eligible]
      split_ifs <;> first | rfl | omega
    have hn (k : Kind) : ¬Tie k l := fun h ↦ h₄ h.2
    simp only [answer,if_neg hl,Kind.leaders,if_neg (hn _),he]
  ext H
  rw [mem_maximizers,mem_maximizers,Result.winners,Result.winners,h]

theorem tie :
    maximizers .classes 88 = {(Family.grid.form 88).expand} ∧
    maximizers .covers 88 =
      {(Family.twos.form 88).expand,(Family.grid.form 88).expand} ∧
    (functions 88).sup (fun H ↦ coverCount (Classes H)) = 505 := by
  refine ⟨?_,?_,by rw [← cover_maximum]; rfl⟩
  · ext H
    rw [mem_maximizers]
    change H ∈ [(Family.grid.form 88).expand] ↔ _
    simp
  ext H
  rw [mem_maximizers]
  change H ∈ [(Family.twos.form 88).expand,(Family.grid.form 88).expand] ↔ _
  simp

theorem not_subset (h : l = 19 ∨ l = 21 ∨ l = 86) :
    ¬maximizers .classes l ⊆ maximizers .covers l := by
  have he : ¬∀ H ∈ (answer .classes l).winners, H ∈ (answer .covers l).winners := by
    rcases h with rfl|rfl|rfl <;> decide
  exact fun hs ↦ he (fun H hh ↦ (mem_maximizers _ _ H).mp
    (hs ((mem_maximizers _ _ H).mpr hh)))

theorem classes_vs_covers (l : ℕ) :
    ¬maximizers .classes l ⊆ maximizers .covers l ↔ l = 19 ∨ l = 21 ∨ l = 86 := by
  refine ⟨fun h ↦ ?_,not_subset⟩
  by_contra hn
  by_cases ht : l = 88
  · subst l
    rw [tie.1,tie.2.1] at h
    exact h (by simp)
  exact h (same (by omega) (by omega) (by omega) ht).le

theorem exceptions (l : ℕ) :
    maximizers .classes l ≠ maximizers .covers l ↔
      l = 19 ∨ l = 21 ∨ l = 86 ∨ l = 88 := by
  constructor
  · intro h
    by_contra hn
    exact h (same (by omega) (by omega) (by omega) (by omega))
  intro h he
  by_cases ht : l = 88
  · subst l
    have hc := congrArg Finset.card he
    rw [count_maximizers,count_maximizers] at hc
    revert hc
    decide
  exact not_subset (by omega) he.le


/-- At the three lengths where no single diagram has both maxima,
a diagram with the most covers sacrifices exactly two vertices. -/
theorem tradeoff (h : l = 19 ∨ l = 21 ∨ l = 86) {H G : HF}
    (hm : H ∈ maximizers .classes l) (hg : G ∈ maximizers .covers l) :
    Nat.card (Classes H) = Nat.card (Classes G) + 2 ∧
      coverCount (Classes G) = coverCount (Classes H) + if l = 86 then 32 else 2 := by
  have hv := (mem_maximizers _ _ _).mp hm
  have hb := (mem_maximizers _ _ _).mp hg
  have hH := ((answer_exact _ _ _).mp hv).1
  have hG := ((answer_exact _ _ _).mp hb).1
  have he :
      ∀ V ∈ (answer .classes l).winners, ∀ E ∈ (answer .covers l).winners,
        ((Calculator.counts? V).getD (0,0)).1 = ((Calculator.counts? E).getD (0,0)).1 + 2 ∧
        ((Calculator.counts? E).getD (0,0)).2 = ((Calculator.counts? V).getD (0,0)).2 +
          if l = 86 then 32 else 2 := by
    rcases h with rfl|rfl|rfl <;> decide
  specialize he H hv G hb
  rw [read_size hH,read_size hG] at he
  exact he

theorem common_iff (hl : 0 < l) :
    (∃ H, H ∈ maximizers .classes l ∧ H ∈ maximizers .covers l) ↔
      l ≠ 19 ∧ l ≠ 21 ∧ l ≠ 86 := by
  constructor
  · rintro ⟨H,hv,he⟩
    have hn : ¬(l = 19 ∨ l = 21 ∨ l = 86) := by
      intro h
      have := (tradeoff h hv he).1
      omega
    omega
  intro hn
  have hp : 0 < (maximizers .classes l).card := by
    rw [count_maximizers]
    split_ifs <;> omega
  obtain ⟨H,h⟩ := Finset.card_pos.mp hp
  have hs : maximizers .classes l ⊆ maximizers .covers l := by
    by_contra hh
    have := (classes_vs_covers l).mp hh
    omega
  exact ⟨H,h,hs h⟩

end FiniteHilbert.Length.Maxima
