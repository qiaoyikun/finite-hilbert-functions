import FiniteHilbert.EndpointBlocks
import FiniteHilbert.ExtractBlockPair

/-! Remove the two endpoint blocks, treating a missing short block separately. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}

theorem StrictInterval.extract (s : StrictInterval L M a q p) (h : Dominates L M) :
    ∃ R, L.Perm (withPair a p q R) := by
  obtain ⟨hp,hq⟩ := s.blocks h
  have hg := s.gap
  exact pair_of_blocks (by omega) hp hq

theorem pair_valid (a : K) (p q : ℕ) (R : Blocks K) :
    valid (withPair a p q R) ↔ valid R := by simp [withPair]

theorem pair_size (a : K) (p q : ℕ) (R : Blocks K) :
    size (withPair a p q R) = p + q + size R := by simp [withPair,Nat.add_assoc]

theorem pair_fixed_size (hp : q < p) (a : K) (R : Blocks K) :
    size (withPair a (p-1) (q+1) R) = size (withPair a p q R) := by
  rw [pair_size,pair_size]
  omega

end FiniteHilbert.Segre.Deformation
