import FiniteHilbert.NestedTransfers

/-! The first strict interval of a proposed intermediate profile must be the whole move. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {N R : Blocks K} {b : K} {u v r : ℕ}

def Adjacent (L : Blocks K) (a : K) (q p : ℕ) : Prop :=
  p = q+2 ∨ ∀ r, q < r → r < p → (a,r) ∉ L

theorem Move.endpoints (h : Move L M a q p) (e : Adjacent L a q p)
    (h₁ : Dominates L N) (h₂ : Dominates N M) (s : StrictInterval L N b u v) :
    a = b ∧ q = u ∧ p = v := by
  obtain ⟨rfl,hl,hr⟩ := h.nested h₂ s
  have hg := s.gap
  refine ⟨rfl,?_⟩
  rcases e with he|he
  · omega
  obtain ⟨hv,hu⟩ := s.blocks h₁
  constructor
  · exact hl.eq_or_lt.resolve_right fun ht ↦ he u ht (by omega) (hu (by omega))
  exact (hr.eq_or_lt.resolve_right fun ht ↦ he v (by omega) ht hv).symm

theorem Move.no_middle (h : Move L M a q p) (e : Adjacent L a q p)
    (hl : valid L) (hn : valid N) (hs : size L = size N)
    (h₁ : Dominates L N) (h₂ : Dominates N M) :
    Dominates N L ∨ Dominates M N := by
  by_cases he : L.Perm N
  · exact Or.inl fun _ _ ↦ le_of_eq (he.symm.map _).sum_eq
  obtain ⟨b,u,v,s⟩ := h₁.interval hl hn hs he
  obtain ⟨rfl,rfl,rfl⟩ := h.endpoints e h₁ h₂ s
  exact Or.inr (h.reached h₁ s)

end FiniteHilbert.Segre.Deformation
