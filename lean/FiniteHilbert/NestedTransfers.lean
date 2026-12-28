import FiniteHilbert.ProfileMove

/-! Intermediate profiles cannot differ outside the original interval. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {N R : Blocks K} {b : K} {u v r : ℕ}

theorem Move.support (h : Move L M a q p) (g : Dominates N M)
    (hj : profile L b j < profile N b j) : a = b ∧ q < j ∧ j < p := by
  have hv := hj.trans_le (g b j)
  rw [h.formula] at hv
  by_contra hn
  rw [if_neg hn,add_zero] at hv
  exact (lt_irrefl _) hv

theorem Move.nested (h : Move L M a q p) (g : Dominates N M)
    (s : StrictInterval L N b u v) : a = b ∧ q ≤ u ∧ v ≤ p := by
  have hg := s.gap
  obtain ⟨he,hl,_⟩ := h.support g (s.inside (u+1) (by omega) (by omega))
  have hh := (h.support g (s.inside (v-1) (by omega) (by omega))).2.2
  exact ⟨he,by omega,by omega⟩

theorem Move.reached (h : Move L M a q p) (g : Dominates L N)
    (s : StrictInterval L N a q p) : Dominates M N := by
  intro t j
  rw [h.formula]
  split
  · rename_i ht
    obtain ⟨rfl,hj,hp⟩ := ht
    exact s.inside _ hj hp
  rw [add_zero]
  exact g t j

end FiniteHilbert.Segre.Deformation
