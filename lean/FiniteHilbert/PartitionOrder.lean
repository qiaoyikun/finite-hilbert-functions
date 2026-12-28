import FiniteHilbert.PairResiduals

/-! Use the classical dominance order on integer partitions within this namespace. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {rows other : List (Blocks ℂ)}

theorem partTail_injective (m : ℕ) : Function.Injective (partTail (m := m)) := by
  intro P Q he
  have hp := le_antisymm ((partProfile_iff P Q).mpr he.le) ((partProfile_iff Q P).mpr he.ge)
  have e : (atLabel 0 P).Perm (atLabel 0 Q) := by
    rw [profile_iff (label_valid _ _) (label_valid _ _)]
    intro t j
    rw [label_profile,label_profile,hp]
  apply Nat.Partition.ext
  simpa [label_parts] using parts_iff.mp e 0

namespace PartitionOrder

scoped instance dominance (m : ℕ) : PartialOrder (Nat.Partition m) :=
  PartialOrder.lift (fun P ↦ OrderDual.toDual (partTail P))
    (OrderDual.toDual.injective.comp (partTail_injective m))

end PartitionOrder

open scoped PartitionOrder

theorem partition_le (P Q : Nat.Partition m) :
    Q ≤ P ↔ partTail P ≤ partTail Q := Iff.rfl

theorem partition_profile (P Q : Nat.Partition m) :
    Q ≤ P ↔ partProfile P ≤ partProfile Q := (partProfile_iff P Q).symm

def partitionEdge (P Q : Nat.Partition m) : Prop := Q ⋖ P

theorem partitionEdge_iff (P Q : Nat.Partition m) :
    partitionEdge P Q ↔ partTail P ≤ partTail Q ∧ ¬partTail Q ≤ partTail P ∧
      ∀ R : Nat.Partition m, partTail P ≤ partTail R → partTail R ≤ partTail Q →
        partTail R ≤ partTail P ∨ partTail Q ≤ partTail R := by
  rw [partitionEdge,covBy_iff_lt_and_eq_or_eq,lt_iff_le_not_ge]
  simp only [← partition_le]
  constructor
  · rintro ⟨⟨h,hn⟩,g⟩
    exact ⟨h,hn,fun R h₁ h₂ ↦ (g R h₂ h₁).elim
      (fun e ↦ .inr e.le) (fun e ↦ .inl e.ge)⟩
  rintro ⟨h,hn,g⟩
  exact ⟨⟨h,hn⟩,fun R h₁ h₂ ↦ (g R h₂ h₁).elim
    (fun e ↦ .inr (le_antisymm h₂ e)) (fun e ↦ .inl (le_antisymm e h₁))⟩

end FiniteHilbert.Segre.Collision
