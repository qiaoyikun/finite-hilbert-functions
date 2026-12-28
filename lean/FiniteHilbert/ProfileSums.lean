import FiniteHilbert.AlignedProfiles

/-! Symmetric sums permit the two comparisons of an interval to use different bijections. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
variable {F : (ℕ → ℕ) → ℕ}

def profileSum (L : Blocks ℂ) (F : (ℕ → ℕ) → ℕ) :=
  ∑ a ∈ rootsOf L, F (profile L a)

theorem profileSum_mono (hx : Represents L x) (hy : Represents M y) (h : y ≤ x)
    (hc : (rootsOf L).card = (rootsOf M).card) (hF : Monotone F) :
    profileSum L F ≤ profileSum M F := by
  obtain ⟨f,hf,he,hle,_⟩ := aligned_profiles hx hy h hc
  rw [profileSum,profileSum,← he,Finset.sum_image hf]
  exact Finset.sum_le_sum fun a ha ↦ hF (hle a ha)

theorem local_strict (hx : Represents L x) (hy : Represents M y) (h : y < x)
    (hc : (rootsOf L).card = (rootsOf M).card) :
    ∃ a b, profile L a < profile M b ∧
      ∀ F : (ℕ → ℕ) → ℕ, Monotone F → F (profile L a) < F (profile M b) →
        profileSum L F < profileSum M F := by
  obtain ⟨f,hf,he,hle,heq⟩ := aligned_profiles hx hy h.le hc
  have hs : ¬∀ a ∈ rootsOf L, profile L a = profile M (f a) := h.ne' ∘ heq
  push_neg at hs
  obtain ⟨a,ha,hne⟩ := hs
  refine ⟨a,f a,lt_of_le_of_ne (hle a ha) hne,fun F hF hlt ↦ ?_⟩
  rw [profileSum,profileSum,← he,Finset.sum_image hf]
  exact Finset.sum_lt_sum (fun b hb ↦ hF (hle b hb)) ⟨a,ha,hlt⟩

end FiniteHilbert.Segre.Collision
