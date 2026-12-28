import FiniteHilbert.ConsecutiveParts

/-! Count the transfers of gap two that pass over an existing part. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n m k : ℕ} {D : Multiset ℕ}

abbrev AtTriple (n k : ℕ) :=
  {P : Nat.Partition n // (k+1 ∈ P.parts ∧ HasPart P k) ∧ 0 < k ∧ HasPart P (k-1)}

theorem triple_zero (n : ℕ) : Nat.card (AtTriple n 0) = 0 :=
  Nat.card_eq_zero.mpr (.inl ⟨fun P ↦ (lt_irrefl 0) P.property.2.1⟩)

theorem triple_succ (n k : ℕ) : Nat.card (AtTriple n (k+1)) = shiftCount n (3*(k+1)) := by
  cases k with
  | zero =>
    have h (P : Nat.Partition n) :
        ((1+1 ∈ P.parts ∧ HasPart P 1) ∧ 0 < 1 ∧ HasPart P (1-1)) ↔
          1+1 ∈ P.parts ∧ HasPart P 1 := by simp [HasPart]
    exact (Nat.card_congr (Equiv.subtypeEquivRight h)).trans (atPair_count n 1)
  | succ k =>
    let D : Multiset ℕ := (k+3) ::ₘ (k+2) ::ₘ {k+1}
    have hd : D.Nodup := by simp [D]
    have hp : ∀ i ∈ D, 0 < i := by simp [D]
    have h (P : Nat.Partition n) :
        ((k+2+1 ∈ P.parts ∧ HasPart P (k+2)) ∧ 0 < k+2 ∧ HasPart P (k+2-1)) ↔
          D ≤ P.parts := by
      rw [Multiset.le_iff_subset hd]
      simp [D,HasPart,and_assoc]
    rw [show 3*(k+1+1) = D.sum by simp [D]; omega]
    exact (Nat.card_congr (Equiv.subtypeEquivRight h)).trans (prescribed_count n hp)

end FiniteHilbert.Segre.Collision
