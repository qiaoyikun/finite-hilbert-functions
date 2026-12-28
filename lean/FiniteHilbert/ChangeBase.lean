import FiniteHilbert.FiniteExtension

/-!
# Changing the base for coordinate rank

Passing from k to the relative algebraic closure of k(B) subtracts
exactly the rank of B from the rank of the joint coordinate set.
-/

noncomputable section
namespace FiniteHilbert.Parameters

variable {k L : Subfield ℂ} {B C : Set ℂ}

private theorem adjoin_as_subring (k : Subfield ℂ) (B : Set ℂ) :
    (Algebra.adjoin k B).toSubring = Subring.closure ((k : Set ℂ) ∪ B) := by
  rw [Algebra.adjoin_eq_ring_closure]
  have he : Set.range (algebraMap k ℂ) = (k : Set ℂ) := Subtype.range_val
  rw [he]

theorem fieldOf_over (h : k ≤ L) (C : Set ℂ) :
    fieldOf L C = fieldOf k ((L : Set ℂ) ∪ C) := by
  have he : (Algebra.adjoin L C).toSubring =
      (Algebra.adjoin k ((L : Set ℂ) ∪ C)).toSubring := by
    rw [adjoin_as_subring,adjoin_as_subring,← Set.union_assoc,
      Set.union_eq_self_of_subset_left (show (k : Set ℂ) ⊆ L from h)]
  ext z
  rw [mem_fieldOf,mem_fieldOf]
  change IsAlgebraic (Algebra.adjoin L C).toSubring z ↔
    IsAlgebraic (Algebra.adjoin k ((L : Set ℂ) ∪ C)).toSubring z
  rw [he]

theorem fieldOf_tower (k : Subfield ℂ) (B C : Set ℂ) :
    fieldOf (fieldOf k B) C = fieldOf k (B ∪ C) := by
  rw [fieldOf_over (base_le k B)]
  apply SetLike.coe_injective
  rw [fieldOf_eq,fieldOf_eq,fieldOf_eq,Matroid.closure_union_closure_left_eq]


theorem trSize_tower (k : Subfield ℂ) (hb : B.Finite) (hc : C.Finite) :
    trSize k B + trSize (fieldOf k B) C = trSize k (B ∪ C) := by
  induction C, hc using Set.Finite.induction_on with
  | empty => simp
  | @insert z C _ hc ih =>
    rw [Set.union_insert]
    by_cases hz : z ∈ fieldOf (fieldOf k B) C
    · rw [trSize_insert_eq _ hc hz,ih]
      rw [fieldOf_tower] at hz
      rw [trSize_insert_eq _ (hb.union hc) hz]
    rw [trSize_insert_new _ hc hz,← Nat.add_assoc,ih]
    rw [fieldOf_tower] at hz
    rw [trSize_insert_new _ (hb.union hc) hz]

theorem rankAt_eq {ι : Type} [Finite ι] (k : Subfield ℂ) (hb : B.Finite) (x : ι → ℂ) :
    rankAt k B x = trSize (fieldOf k B) (Set.range x) :=
  Nat.add_left_cancel ((rankAt_add k hb x).trans
    (trSize_tower k hb (Set.finite_range x)).symm)

end FiniteHilbert.Parameters
