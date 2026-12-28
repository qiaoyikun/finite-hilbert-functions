import FiniteHilbert.ExtractEndpoints

/-! A transfer fills one unit of a strict interval and changes nothing else. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}

variable {R : Blocks K}

theorem pair_profile (a t : K) (p q : ℕ) (R : Blocks K) (j : ℕ) :
    profile (withPair a p q R) t j =
      (if a = t then min j p + min j q else 0) + profile R t j := by
  simp only [withPair,profile_append,single_profile]
  split <;> omega

theorem profile_transfer (hp : q < p) (a t : K) (R : Blocks K) (j : ℕ) :
    profile (withPair a (p-1) (q+1) R) t j =
      profile (withPair a p q R) t j + if a = t ∧ q < j ∧ j < p then 1 else 0 := by
  rw [pair_profile,pair_profile]
  by_cases he : a = t
  · simp only [he,eq_self_iff_true,true_and,if_true]
    split <;> omega
  rw [if_neg he,if_neg he,if_neg (by tauto),add_zero]

theorem StrictInterval.advance (s : StrictInterval L M a q p) (h : Dominates L M)
    (he : L.Perm (withPair a p q R)) :
    Dominates (withPair a (p-1) (q+1) R) M := by
  intro t j
  have hg := s.gap
  have hv : profile L t j = profile (withPair a p q R) t j := (he.map _).sum_eq
  rw [profile_transfer (by omega : q < p),← hv]
  split
  · rename_i ht
    obtain ⟨rfl,hj,hp⟩ := ht
    exact s.inside j hj hp
  rw [add_zero]
  exact h t j

end FiniteHilbert.Segre.Deformation
