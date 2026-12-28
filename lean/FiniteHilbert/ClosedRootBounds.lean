import FiniteHilbert.MaximumRestrictionRoots
import FiniteHilbert.ClosedQuadraticRanks
import FiniteHilbert.PencilActiveBound

/-! Lexicographic bounds on the normal rank and maximum number of roots are closed. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}
variable {q : I →ₗ[ℂ] Vec r} {D : Blocks ℂ} {d : ℕ}
variable {R : Projection r 2} {x y : Classes [1,n,2]} {M : List ℕ}

def rootIdeal (n m k : ℕ) := {x : Classes [1,n,2] |
  normalRank x < m ∨ normalRank x = m ∧ maxRoots x ≤ k}

theorem root_closed (n m k : ℕ) : IsClosed (rootIdeal n m k) := by
  by_cases hm : 2 ≤ m
  · have he : rootIdeal n m k = {x : Classes [1,n,2] | normalRank x ≤ m-1} ∪
        ({x | normalRank x ≤ m} ∩ supportIdeal n m k) := by
      ext x
      change (normalRank x < m ∨ normalRank x = m ∧ maxRoots x ≤ k) ↔
        normalRank x ≤ m-1 ∨ normalRank x ≤ m ∧ x ∈ supportIdeal n m k
      by_cases hx : normalRank x = m
      · rw [max_roots_le,hx]
        simp [show ¬ m ≤ m-1 by omega]
      have : normalRank x < m ↔ normalRank x ≤ m-1 := by omega
      rw [this]
      exact ⟨fun h ↦ .inl (h.resolve_right fun t ↦ hx t.1),
        fun h ↦ .inl (h.elim id fun t ↦ by have := t.1; omega)⟩
    rw [he]
    exact (normal_closed n 2 _).union ((normal_closed n 2 _).inter (support_closed n k hm))
  have he : rootIdeal n m k = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x
    have := rank_min x
    change ¬(normalRank x < m ∨ normalRank x = m ∧ maxRoots x ≤ k)
    omega
  rw [he]
  exact isClosed_empty

theorem max_roots_mono (hle : y ≤ x) (hn : normalRank x = normalRank y) :
    maxRoots y ≤ maxRoots x := by
  rw [max_roots_le,← hn]
  exact support_lower (rank_min x) ((max_roots_le x _).mp le_rfl) hle

end FiniteHilbert.Segre.Kronecker
