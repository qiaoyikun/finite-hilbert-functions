import FiniteHilbert.SeparatingGrid

/-! A bounded search with early termination when the upper bound is attained. -/
namespace FiniteHilbert.Moments

variable {s B : ℕ} {F : ℕ → ℕ}

def seek (F : ℕ → ℕ) (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,F 0)
  | n + 1 =>
    let a := seek F s n
    if a.2 = s then a else
    let c := F (n+1)
    if a.2 < c then (n+1,c) else a

structure Maximizes (F : ℕ → ℕ) (B : ℕ) (a : ℕ × ℕ) : Prop where
  index : a.1 ≤ B
  value : F a.1 = a.2
  bound : ∀ i ≤ B, F i ≤ a.2
  first : ∀ i < a.1, F i < a.2

theorem seek_spec (h : ∀ i, F i ≤ s) (B : ℕ) : Maximizes F B (seek F s B) := by
  induction B with
  | zero => simp [seek,Maximizes.mk]
  | succ n ih =>
    let a := seek F s n
    have prev : F (n+1) ≤ a.2 → Maximizes F (n+1) a := by
      intro hn
      refine ⟨ih.index.trans n.le_succ,ih.value,fun i hi ↦ ?_,ih.first⟩
      rcases hi.eq_or_lt with rfl|hlt
      · exact hn
      exact ih.bound i (Nat.le_of_lt_succ hlt)
    rw [seek]
    change Maximizes _ _ (if a.2 = s then a else if a.2 < F (n+1) then _ else _)
    split
    · rename_i he
      exact prev (he.symm ▸ h _)
    split
    · rename_i he
      have hb : ∀ i < n+1, F i < F (n+1) :=
        fun i hi ↦ lt_of_le_of_lt (ih.bound i (Nat.le_of_lt_succ hi)) he
      refine ⟨le_rfl,rfl,fun i hi ↦ ?_,hb⟩
      exact hi.eq_or_lt.elim (fun e ↦ le_of_eq (congrArg F e)) (fun hl ↦ (hb _ hl).le)
    exact prev (le_of_not_gt ‹_›)

end FiniteHilbert.Moments
