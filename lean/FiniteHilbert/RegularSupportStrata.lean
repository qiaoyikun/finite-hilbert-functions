import FiniteHilbert.RealizePencilSupport

/-! Count and measure all regular classes with a prescribed support size. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
open Parameters
variable {P : Blocks ℂ → Prop} {s : ℕ}

def stratum (n s : ℕ) := realizeSet n (fun L ↦ (rootsOf L).card = s)

theorem support_stable (s : ℕ) : StableLabels (fun L ↦ (rootsOf L).card = s) := by
  intro L h f hf
  rwa [relabel_roots,Finset.card_image_of_injOn hf]

theorem peak_stratum (hn : 2 ≤ n) (hs : 0 < s) (hl : s ≤ n) :
    PeakSupport n (fun L ↦ (rootsOf L).card = s) s := by
  obtain ⟨L,hx,_,he⟩ := realize_support hn hs hl
  exact ⟨⟨L,hx,he,he⟩,fun _ _ _ hh ↦ hh.le⟩

theorem nonempty_iff (hn : 2 ≤ n) :
    (stratum n s).Nonempty ↔ 0 < s ∧ s ≤ n := by
  constructor
  · rintro ⟨x,L,hx,rfl⟩
    exact support_range hx
  rintro ⟨hs,hl⟩
  obtain ⟨L,⟨x,hx⟩,_,he⟩ := realize_support hn hs hl
  exact ⟨x,L,hx,he⟩

theorem stratum_constructible (n s : ℕ) : Moduli.Constructible (stratum n s) :=
  realize_constructible n (support_stable s)

theorem stratum_dimension (hn : 2 ≤ n) (hs : 0 < s) (hl : s ≤ n) :
    affineDim (code '' stratum n s) = natDim (s-3) :=
  family_dimension (support_stable s) (peak_stratum hn hs hl)

theorem stratum_spectrum (hn : 2 ≤ n) (hs : 0 < s) (hl : s ≤ n) (k : Subfield ℂ) (r : ℕ) :
    (∃ x ∈ stratum n s, count k x = r) ↔ r ≤ s-3 ∧ Available k r :=
  family_spectrum (support_stable s) (peak_stratum hn hs hl) k r

theorem stratum_finite (n : ℕ) (hs : s ≤ 3) : (stratum n s).Finite :=
  (finite_family_iff n (support_stable s)).mpr fun _ _ _ he ↦ he.le.trans hs

theorem stratum_continuum (hn : 2 ≤ n) (hs : 4 ≤ s) (hl : s ≤ n) :
    Nonempty (↥(stratum n s) ≃ ℂ) := by
  obtain ⟨L,⟨x,hx⟩,_,he⟩ := realize_support hn (by omega) hl
  exact family_continuum (support_stable s) hx he (he.symm ▸ hs)

end FiniteHilbert.Segre.Determinants
