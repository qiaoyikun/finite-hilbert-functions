import FiniteHilbert.BoundedDescent

/-!
# Enlarging the base field decreases the parameter count

The statement is independent of cardinal assumptions on either field.
-/
open HilbertModality
namespace FiniteHilbert.Parameters

variable {k L : Subfield ℂ}

theorem trSize_antitone {B : Set ℂ} (hf : B.Finite) (h : k ≤ L) :
    trSize L B ≤ trSize k B := by
  induction B, hf using Set.Finite.induction_on with
  | empty => simp
  | @insert z B _ hb ih =>
    by_cases hz : z ∈ fieldOf k B
    · have hc : z ∈ fieldOf L B := by
        rw [fieldOf_over h]
        exact fieldOf_mono k Set.subset_union_right hz
      rw [trSize_insert_eq _ hb hz,trSize_insert_eq _ hb hc]
      exact ih
    rw [trSize_insert_new _ hb hz]
    exact (trSize_insert L hb z).trans (Nat.add_le_add_right ih 1)

theorem count_antitone {H : HF} (a : Classes H) (h : k ≤ L) :
    count L a ≤ count k a := by
  rw [← code_rank,← code_rank]
  exact trSize_antitone (Set.finite_range _) h

end FiniteHilbert.Parameters
