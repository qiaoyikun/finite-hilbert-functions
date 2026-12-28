import FiniteHilbert.TransferProfile
import FiniteHilbert.TransferMeasure

/-! Count strict transfers, allowing permutations between consecutive moves. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}

inductive Path {K : Type*} : Blocks K → Blocks K → ℕ → Prop
  | perm {L M : Blocks K} (h : L.Perm M) : Path L M 0
  | step {L M R : Blocks K} {a : K} {q p k : ℕ}
      (hp : q+2 ≤ p) (he : L.Perm (withPair a p q R))
      (tail : Path (withPair a (p-1) (q+1) R) M k) : Path L M (k+1)

variable {k : ℕ}

theorem Path.size_eq (h : Path L M k) : size L = size M := by
  induction h with
  | perm he => exact (he.map _).sum_eq
  | @step L M R a q p k hp he _ ih =>
    rw [← ih,pair_fixed_size (by omega : q < p)]
    exact (he.map _).sum_eq

theorem Path.mono (h : Path L M k) : Dominates L M := by
  induction h with
  | perm he => exact fun _ _ ↦ le_of_eq (he.map _).sum_eq
  | @step L M R a q p k hp he _ ih =>
    intro t j
    apply le_trans _ (ih t j)
    rw [profile_transfer (by omega : q < p)]
    exact le_add_right (le_of_eq (he.map _).sum_eq)

theorem Path.bound (h : Path L M k) : blockSquare M + 2*k ≤ blockSquare L := by
  induction h with
  | perm he =>
    rw [mul_zero,add_zero]
    exact le_of_eq (he.symm.map _).sum_eq
  | @step L M R a q p k hp he _ ih =>
    have e : blockSquare L = blockSquare (withPair a p q R) := (he.map _).sum_eq
    rw [e,← transfer_drop (by omega : q < p)]
    omega

end FiniteHilbert.Segre.Deformation
