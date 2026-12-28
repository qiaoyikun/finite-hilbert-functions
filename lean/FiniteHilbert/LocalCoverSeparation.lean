import FiniteHilbert.TransferSum
import FiniteHilbert.LocalCoverInterval
import FiniteHilbert.SeparatingCounts

/-! A strict algebra step in the interval must cross the same local cover. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
variable {F : (ℕ → ℕ) → ℕ}
variable {R : Blocks ℂ} {q p : ℕ} {w : Classes [1,n,2]}

theorem segment_endpoints (hc : ProfileCover L M) (hl : valid L)
    (hn : valid N) (hr : valid R) (he : size L = size M)
    (hu : profile L a ≤ profile N b ∧ profile R c ≤ profile M a)
    (h : profile N b < profile R c) :
    profile N b = profile L a ∧ profile R c = profile M a := by
  exact ⟨(local_interval hc hl hn he hu.1 (h.le.trans hu.2)).resolve_right (h.trans_le hu.2).ne,
    (local_interval hc hl hr he (hu.1.trans h.le) hu.2).resolve_left (hu.1.trans_lt h).ne'⟩

theorem strict_segment (hc : ProfileCover L M) (hd : Move L M a q p)
    (hx : Represents L x) (hy : Represents M y)
    (hz : Represents N z) (hw : Represents R w)
    (hxz : z ≤ x) (hzw : w < z) (hwy : y ≤ w) :
    profileSum N (past (profile L a)) < profileSum R (past (profile L a)) := by
  have he := hx.properties.2.trans hy.properties.2.symm
  have hS := same_support hx.properties.1.1 hy.properties.1.1 he hc.1
  have hs := congrArg Finset.card hS
  have h₁ := support_le hx hz hxz
  have h₂ := support_le hz hw hzw.le
  have h₃ := support_le hw hy hwy
  obtain ⟨b,c,hl,hf⟩ := local_strict hz hw hzw (by omega)
  have hu : profile L a ≤ profile N b ∧ profile R c ≤ profile M a := by
    apply separated_interval hl
    intro G hg hg'
    have g₁ := profileSum_mono hx hz hxz (by omega) hg
    have g₂ := profileSum_mono hw hy hwy (by omega) hg
    have g₃ := hf G hg hg'
    have g₄ := move_sum hd hS G
    omega
  have hnb := (segment_endpoints hc hx.properties.1.1 hz.properties.1.1
    hw.properties.1.1 he hu hl).1
  apply hf _ (past_mono _)
  rw [← hnb]
  simp [past,hl.not_ge]

end FiniteHilbert.Segre.Collision
