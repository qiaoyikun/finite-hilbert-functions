import FiniteHilbert.ProfileSums
import FiniteHilbert.BlockCoverRule

/-! Exact variation of any statistic when just one profile changes. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
variable {F : (ℕ → ℕ) → ℕ}

theorem same_support (hl : valid L) (hm : valid M) (hs : size L = size M)
    (hd : Dominates L M) : rootsOf L = rootsOf M := by
  ext t
  have he := hd.totals hl hs t
  constructor
  · intro ht
    by_contra hn
    exact (total_pos hl ht).ne' (he.trans (total_off hn))
  intro ht
  by_contra hn
  exact (total_pos hm ht).ne' (he.symm.trans (total_off hn))

theorem move_root {q p : ℕ} (hd : Move L M a q p) : a ∈ rootsOf M := by
  by_contra hn
  have hg := hd.gap
  have hh := hd.interval.inside (q+1) (by omega) (by omega)
  rw [profile_off hn] at hh
  omega

theorem move_sum {q p : ℕ} (hd : Move L M a q p) (he : rootsOf L = rootsOf M)
    (F : (ℕ → ℕ) → ℕ) :
    profileSum L F + F (profile M a) = profileSum M F + F (profile L a) := by
  have ha := move_root hd
  have hs : ∑ t ∈ (rootsOf M).erase a, F (profile L t) =
      ∑ t ∈ (rootsOf M).erase a, F (profile M t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hn := (Finset.mem_erase.mp ht).1.symm
    refine congrArg F (funext fun j ↦ ?_)
    simp [hd.formula,hn]
  rw [profileSum,profileSum,he,← Finset.sum_erase_add _ (fun t ↦ F (profile L t)) ha,
    ← Finset.sum_erase_add _ (fun t ↦ F (profile M t)) ha,hs]
  omega

end FiniteHilbert.Segre.Collision
