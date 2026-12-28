import FiniteHilbert.ProfileCovers

/-! Replace comparison of all nullities by a single replacement in a common list. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}
variable {N R : Blocks K} {b : K} {u v r : ℕ}

theorem Move.lists (h : Move L M a q p) (hl : valid L) (hm : valid M) :
    ∃ R, L.Perm (withPair a p q R) ∧ M.Perm (withPair a (p-1) (q+1) R) := by
  obtain ⟨R,he⟩ := h.interval.extract h.mono
  have hv : valid (withPair a p q R) := fun x hx ↦ hl x (he.mem_iff.mpr hx)
  refine ⟨R,he,(profile_iff hm ((pair_valid ..).mpr ((pair_valid ..).mp hv))).mpr ?_⟩
  intro t j
  rw [h.formula,(move_of_pair h.gap he).formula]

def BlockCover (L M : Blocks K) : Prop :=
  ∃ a q p R, q+2 ≤ p ∧ Adjacent L a q p ∧ L.Perm (withPair a p q R) ∧
    M.Perm (withPair a (p-1) (q+1) R)

theorem block_cover_iff (hl : valid L) (hm : valid M) (hs : size L = size M) :
    ProfileCover L M ↔ BlockCover L M := by
  rw [profile_cover_iff hl hm hs]
  constructor
  · rintro ⟨a,q,p,h,e⟩
    obtain ⟨R,hu,hv⟩ := h.lists hl hm
    exact ⟨a,q,p,R,h.gap,e,hu,hv⟩
  rintro ⟨a,q,p,R,hg,e,hu,hv⟩
  refine ⟨a,q,p,⟨hg,fun t j ↦ ?_⟩,e⟩
  exact (show profile M t j = profile (withPair a (p-1) (q+1) R) t j from
    (hv.map _).sum_eq).trans ((move_of_pair hg hu).formula t j)

end FiniteHilbert.Segre.Deformation
