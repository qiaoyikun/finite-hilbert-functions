import FiniteHilbert.SingletonTotals
import FiniteHilbert.AllowedCollision

/-! The complete two-point multiplicity formula for a collision. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
open Four

def weights (n m : ℕ) (b c t : ℂ) : ℕ :=
  (if b = t then m else 0) + (if c = t then n-m else 0)

def TwoWeights (n m : ℕ) (L : Blocks ℂ) : Prop := ∃ b c, total L = weights n m b c

theorem total_size (L : Blocks ℂ) (a : ℂ) : total L a ≤ size L := by
  simpa using sum_total_le L {a}

theorem exception_total (L : Blocks ℂ) (a b c : ℂ) :
    total (relabel L (BinaryForms.exception a b c)) = weights (size L) (total L a) b c := by
  funext t
  induction L with
  | nil => simp [relabel,weights]
  | cons z L ih =>
    obtain ⟨u,m⟩ := z
    change total ((BinaryForms.exception a b c u,m)::relabel L (BinaryForms.exception a b c)) t
      = weights (size ((u,m)::L)) (total ((u,m)::L) a) b c t
    rw [total_cons,ih,total_cons,size_cons]
    have hl := total_size L a
    unfold weights BinaryForms.exception
    split_ifs <;> omega

theorem simple_weights (hu : Function.Injective u) (hn : 1 ≤ n) (a b c : ℂ) :
    TwoWeights n 1 (relabel (singles u) (BinaryForms.exception a b c)) := by
  have ht := reduced_total hu a
  rw [TwoWeights,exception_total,Diagonal.size_singles]
  rcases Nat.eq_zero_or_pos (total (singles u) a) with h|h
  · refine ⟨c,c,?_⟩
    funext t
    unfold weights
    split_ifs <;> omega
  exact ⟨b,c,by rw [show total (singles u) a = 1 by omega]⟩

end FiniteHilbert.Segre.Collision
