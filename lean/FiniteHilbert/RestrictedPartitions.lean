import FiniteHilbert.PartitionLayerCounts

/-! Count partitions by a lower bound on the allowed parts. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n m k i : ℕ}

abbrev Restricted (k n : ℕ) := {P : Nat.Partition n // ∀ i ∈ P.parts, k ≤ i}

def restricted (k n : ℕ) := Nat.card (Restricted k n)

theorem restricted_one (n : ℕ) : restricted 1 n = partCount n := by
  have hb : Function.Bijective (fun P : Restricted 1 n ↦ P.val) :=
    ⟨Subtype.val_injective,fun P ↦ ⟨⟨P,fun _ hi ↦ P.parts_pos hi⟩,rfl⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hb)).trans Nat.card_eq_fintype_card

theorem restricted_empty (h : n < k) (P : Restricted k n) : P.val.parts = 0 :=
  Multiset.eq_zero_of_forall_notMem fun _ hj ↦
    h.not_ge ((P.property _ hj).trans ((Multiset.le_sum_of_mem hj).trans P.val.parts_sum.le))

theorem restricted_base (h : n < k) : restricted k n = if n = 0 then 1 else 0 := by
  rw [restricted]
  split
  · subst n
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun P Q ↦ Subtype.ext (Nat.Partition.ext
      ((restricted_empty h P).trans (restricted_empty h Q).symm))⟩,?_⟩
    exact ⟨⟨⟨0,by simp,by simp⟩,by simp⟩⟩
  rename_i hn
  apply Nat.card_eq_zero.mpr
  refine .inl ⟨fun P ↦ hn ?_⟩
  simpa [restricted_empty h P] using P.val.parts_sum.symm

end FiniteHilbert.Segre.Collision
