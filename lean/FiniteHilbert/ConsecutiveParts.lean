import FiniteHilbert.PrescribedParts
import FiniteHilbert.PartitionTransfer

/-! Count one marked size and two consecutive sizes, treating zero as always available. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n m k : ℕ} {D : Multiset ℕ}

abbrev AtSize (n k : ℕ) := {P : Nat.Partition n // k+1 ∈ P.parts}

abbrev AtPair (n k : ℕ) :=
  {P : Nat.Partition n // k+1 ∈ P.parts ∧ HasPart P k}

theorem atSize_count (n k : ℕ) : Nat.card (AtSize n k) = shiftCount n (k+1) := by
  let D : Multiset ℕ := {k+1}
  have h (P : Nat.Partition n) : k+1 ∈ P.parts ↔ D ≤ P.parts := Multiset.singleton_le.symm
  exact (Nat.card_congr (Equiv.subtypeEquivRight h)).trans
    (by simpa only [D,Multiset.sum_singleton] using prescribed_count n (D := D) (by simp [D]))

theorem atPair_count (n k : ℕ) : Nat.card (AtPair n k) = shiftCount n (2*k+1) := by
  cases k with
  | zero =>
    have e (P : Nat.Partition n) : 0+1 ∈ P.parts ∧ HasPart P 0 ↔ 0+1 ∈ P.parts := by
      simp [HasPart]
    exact (Nat.card_congr (Equiv.subtypeEquivRight e)).trans (atSize_count n 0)
  | succ k =>
    let D : Multiset ℕ := (k+2) ::ₘ {k+1}
    have hd : D.Nodup := by simp [D]
    have hp : ∀ i ∈ D, 0 < i := by simp [D]
    have h (P : Nat.Partition n) :
        k+1+1 ∈ P.parts ∧ HasPart P (k+1) ↔ D ≤ P.parts := by
      rw [Multiset.le_iff_subset hd]
      simp [D,HasPart]
    rw [show 2*(k+1)+1 = D.sum by simp [D]; omega]
    exact (Nat.card_congr (Equiv.subtypeEquivRight h)).trans (prescribed_count n hp)

end FiniteHilbert.Segre.Collision
