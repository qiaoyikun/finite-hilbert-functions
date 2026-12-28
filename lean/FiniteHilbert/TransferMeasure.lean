import FiniteHilbert.ExtractEndpoints
import Mathlib.Tactic.Ring

/-! Compute the exact decrease, including a transfer to length zero. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}

theorem single_square (a : K) (m : ℕ) : blockSquare (singleBlock a m) = m^2 := by
  cases m <;> simp [singleBlock,blockSquare]

theorem pair_square (a : K) (p q : ℕ) (R : Blocks K) :
    blockSquare (withPair a p q R) = p^2 + q^2 + blockSquare R := by
  rw [← single_square a p,← single_square a q]
  simp only [withPair,blockSquare,List.map_append,List.sum_append]

theorem transfer_drop (hp : q < p) (a : K) (R : Blocks K) :
    blockSquare (withPair a (p-1) (q+1) R) + 2*(p-q-1) =
      blockSquare (withPair a p q R) := by
  rw [pair_square,pair_square]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show q+1 ≤ p from hp)
  rw [hd,show q+1+d-1=q+d by omega,show q+1+d-q-1=d by omega]
  ring

theorem transfer_lt {R : Blocks K} (hp : q+2 ≤ p)
    (he : L.Perm (withPair a p q R)) :
    blockSquare (withPair a (p-1) (q+1) R) < blockSquare L := by
  have hs : blockSquare L = blockSquare (withPair a p q R) := (he.map _).sum_eq
  rw [hs,← transfer_drop (by omega : q < p)]
  omega

end FiniteHilbert.Segre.Deformation
