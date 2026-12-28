import FiniteHilbert.ProperSubmove
import FiniteHilbert.AdjacentTransfer

/-! An intervening block splits a longer transfer into a nontrivial comparison. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {N R : Blocks K} {b : K} {u v r : ℕ}

theorem Move.subpair (h : Move L M a q p) (he : ¬ Adjacent L a q p) :
    ∃ u v R, u+2 ≤ v ∧ q ≤ u ∧ v ≤ p ∧ (q < u ∨ v < p) ∧ L.Perm (withPair a v u R) := by
  unfold Adjacent at he
  push_neg at he
  obtain ⟨hn,r,hl,hr,hm⟩ := he
  obtain ⟨hp,hq⟩ := h.interval.blocks h.mono
  by_cases hy : q+2 ≤ r
  · obtain ⟨R,hR⟩ := pair_of_blocks hl hm hq
    exact ⟨q,r,R,hy,le_rfl,hr.le,.inr hr,hR⟩
  obtain ⟨R,hR⟩ := pair_of_blocks hr hp (fun _ ↦ hm)
  exact ⟨r,p,R,by omega,hl.le,le_rfl,.inl hl,hR⟩

theorem Move.middle (h : Move L M a q p) (he : ¬ Adjacent L a q p) (hl : valid L) :
    ∃ N : Blocks K, valid N ∧ size N = size L ∧ Dominates L N ∧ ¬ Dominates N L ∧
      Dominates N M ∧ ¬ Dominates M N := by
  obtain ⟨u,v,R,hg,hu,hv,hs,hR⟩ := h.subpair he
  have g := move_of_pair hg hR
  have hr := (pair_valid ..).mp (show valid (withPair a v u R) from
    fun x hx ↦ hl x (hR.mem_iff.mpr hx))
  exact ⟨_,(pair_valid ..).mpr hr,
    (pair_fixed_size (by omega : u < v) a R).trans (hR.symm.map _).sum_eq,
    g.mono,g.strict,h.submove g hu hv,h.proper g hs⟩

end FiniteHilbert.Segre.Deformation
