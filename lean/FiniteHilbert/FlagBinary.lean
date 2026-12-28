import FiniteHilbert.Ballot
import FiniteHilbert.FlagGlue

/-!
# Counts in F4 by position in a row
-/

noncomputable section
namespace FiniteHilbert.Flags

open Binary

theorem children_succ {j : ℕ} (i : Fin j) : children i.succ = {i.castSucc} := by
  ext x
  simp only [children,Set.mem_setOf_eq,chain_cov,Set.mem_singleton_iff,
    Fin.val_succ,Fin.ext_iff,Fin.coe_castSucc,Nat.succ.injEq]

theorem binary_ways (j m : ℕ) (x : Fin (j+1)) :
    ways ((rows j m).first.send x) = ballot m x.val := by
  induction m generalizing j with
  | zero =>
    change Nat.card (Flag (Set.Iio x)) = 1
    exact Nat.card_unique
  | succ m ih =>
    induction x using Fin.induction with
    | zero =>
      rw [rows,prepend_ways,children_empty (show IsMin (0 : Fin (j+1)) from isMin_bot),
        total_empty,Nat.add_zero,ih]
      exact (ballot_start m).symm
    | succ i hi =>
      rw [rows,prepend_ways,children_succ,total_one,ih]
      rw [rows] at hi
      rw [hi]
      exact (ballot_step m i.val).symm

theorem rows_count (j m : ℕ) : Nat.card (Flag (rows j m).V) = ballot m j := by
  rw [top_count _ (rows j m).top,binary_ways]
  rfl

theorem ladder_count (t : ℕ) : Nat.card (Flag (ladder t).V) = t+1 :=
  (rows_count t 1).trans (ballot_one t)

theorem triangle_count (t : ℕ) : Nat.card (Flag (triangle t).V) = catalan (t+1) :=
  (rows_count 1 t).trans (ballot_catalan t)

end FiniteHilbert.Flags
