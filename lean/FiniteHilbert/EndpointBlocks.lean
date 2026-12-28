import FiniteHilbert.ProfileInterval

/-! Read off removable blocks at the ends of a strict interval. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}

theorem Dominates.endpoint (h : Dominates L M) (hj : 0 < j)
    (he : profile L a j = profile M a j)
    (hs : profile L a (j-1) < profile M a (j-1) ∨
      profile L a (j+1) < profile M a (j+1)) :
    M.count (a,j) < L.count (a,j) := by
  have hl := difference L a (j-1)
  have hm := difference M a (j-1)
  rw [show j-1+1=j by omega,show j-1+2=j+1 by omega] at hl hm
  have := h a (j-1)
  have := h a (j+1)
  omega

theorem StrictInterval.blocks (s : StrictInterval L M a q p) (h : Dominates L M) :
    (a,p) ∈ L ∧ (0 < q → (a,q) ∈ L) := by
  have hg := s.gap
  constructor
  · exact List.count_pos_iff.mp ((Nat.zero_le _).trans_lt
      (h.endpoint (by omega) s.right (.inl (s.inside _ (by omega) (by omega)))))
  intro hq
  exact List.count_pos_iff.mp ((Nat.zero_le _).trans_lt
    (h.endpoint hq s.left (.inr (s.inside _ (by omega) (by omega)))))

end FiniteHilbert.Segre.Deformation
