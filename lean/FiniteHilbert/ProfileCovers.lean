import FiniteHilbert.IntermediateTransfer
import FiniteHilbert.TransferFactorization

/-! Classify the covers of the profile order over any label set. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {N R : Blocks K} {b : K} {u v r : ℕ}

def ProfileCover (L M : Blocks K) : Prop :=
  Dominates L M ∧ ¬ Dominates M L ∧
    ∀ N : Blocks K, valid N → size N = size L →
      Dominates L N → Dominates N M → Dominates N L ∨ Dominates M N

theorem ProfileCover.move (h : ProfileCover L M) (hl : valid L) (hm : valid M)
    (hs : size L = size M) : ∃ a q p, Move L M a q p := by
  obtain ⟨k,hk⟩ := h.1.path hl hm hs
  cases hk with
  | perm he => exact False.elim (h.2.1 (fun _ _ ↦ le_of_eq (he.symm.map _).sum_eq))
  | @step _ _ R a q p k hp he tail =>
    have hu := move_of_pair hp he
    have hv : valid (withPair a p q R) := fun x hx ↦ hl x (he.mem_iff.mpr hx)
    have hw := (pair_valid a (p-1) (q+1) R).mpr ((pair_valid ..).mp hv)
    have hu' := (h.2.2 _ hw (tail.size_eq.trans hs.symm) hu.mono tail.mono).resolve_left
      hu.strict
    refine ⟨a,q,p,hp,fun t j ↦ ?_⟩
    rw [le_antisymm (hu' t j) (tail.mono t j),hu.formula]

theorem profile_cover_iff (hl : valid L) (hm : valid M) (hs : size L = size M) :
    ProfileCover L M ↔ ∃ a q p, Move L M a q p ∧ Adjacent L a q p := by
  constructor
  · intro h
    obtain ⟨a,q,p,g⟩ := h.move hl hm hs
    refine ⟨a,q,p,g,?_⟩
    by_contra he
    obtain ⟨N,hn,hd,h₁,h₂,h₃,h₄⟩ := g.middle he hl
    exact h₄ ((h.2.2 N hn hd h₁ h₃).resolve_left h₂)
  rintro ⟨a,q,p,g,e⟩
  exact ⟨g.mono,g.strict,fun _ hn hd ↦ g.no_middle e hl hn hd.symm⟩

end FiniteHilbert.Segre.Deformation
