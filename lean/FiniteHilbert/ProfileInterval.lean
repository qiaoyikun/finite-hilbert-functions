import FiniteHilbert.ProfileDominance

/-! Isolate one nonempty interval of strict nullity differences. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}

structure StrictInterval (L M : Blocks K) (a : K) (q p : ℕ) : Prop where
  gap : q+2 ≤ p
  left : profile L a q = profile M a q
  right : profile L a p = profile M a p
  inside : ∀ j, q < j → j < p → profile L a j < profile M a j

theorem Dominates.interval (h : Dominates L M) (hl : valid L) (hm : valid M)
    (hs : size L = size M) (hne : ¬L.Perm M) :
    ∃ a q p, StrictInterval L M a q p := by
  rw [profile_iff hl hm] at hne
  push_neg at hne
  obtain ⟨a,j,hj⟩ := hne
  have hn : ∃ i, profile L a i ≠ profile M a i := ⟨j,hj⟩
  let i := Nat.find hn
  have hi : profile L a i ≠ profile M a i := Nat.find_spec hn
  have hz : i ≠ 0 := fun he ↦ hi (by simp [he])
  have he : ∃ k, i < k ∧ profile L a k = profile M a k :=
    ⟨i+size L+1,by omega,h.full hl hs _ (by omega)⟩
  let p := Nat.find he
  have hp : i < p ∧ profile L a p = profile M a p := Nat.find_spec he
  refine ⟨a,i-1,p,by omega,?_,hp.2,?_⟩
  · exact not_ne_iff.mp (Nat.find_min hn (show i-1 < i by omega))
  intro k hk hk'
  refine lt_of_le_of_ne (h a k) fun e ↦ ?_
  by_cases heq : k = i
  · exact hi (heq ▸ e)
  exact Nat.find_min he hk' ⟨by omega,e⟩

end FiniteHilbert.Segre.Deformation
