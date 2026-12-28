import FiniteHilbert.ResidualGrowth
import FiniteHilbert.LocallyClosedArrows
import FiniteHilbert.NormalRankSpectrum

/-! Recover the residual size from one defect at known normal rank. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
open Parameters
variable {u : Classes [1,r,2]} (K : Subfield ℂ)
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}
open Determinants
variable {b a z : ℕ}

def residualSize (x : Classes [1,n,2]) :=
  normalRank x + 2 * indexDefect x ((n+1)/2) - 2 * (((n+1)/2) * (n - normalRank x))

theorem Presents.residual (h : Presents L H x) : residualSize x = r := by
  have hn := h.normal
  have hr := h.rank_eq
  have hd := h.linear (le_refl ((n+1)/2))
  rw [residualSize,h.defect_eq,show n - normalRank x = L.length by omega]
  omega

theorem residual_test (hx : x ∈ exactRank n b) :
    r ≤ residualSize x ↔
      (r + 2*(((n+1)/2)*(n-b)) + 1 - b)/2 ≤ indexDefect x ((n+1)/2) := by
  rw [residualSize,show normalRank x = b from hx]
  have he : 2*(((n+1)/2)*(n-b)) ≤ b + 2*indexDefect x ((n+1)/2) := by
    obtain ⟨L,s,R,h⟩ := presentation x
    have hn := h.normal
    have hl := h.linear (le_refl ((n+1)/2))
    have ha := h.rank_eq
    change normalRank x = b at hx
    rw [h.defect_eq,show n-b = L.length by omega]
    omega
  omega

theorem residual_closed (n b r : ℕ) :
    ∃ C : Set (Classes [1,n,2]), IsClosed C ∧
      {x ∈ exactRank n b | r ≤ residualSize x} = exactRank n b ∩ C := by
  refine ⟨_,defect_closed n ((n+1)/2) ((r + 2*(((n+1)/2)*(n-b)) + 1 - b)/2),?_⟩
  ext x
  exact and_congr_right (fun hx ↦ residual_test hx)

def residualStratum (n b r : ℕ) := {x ∈ exactRank n b | residualSize x = r}

theorem residual_locallyClosed (n b r : ℕ) : IsLocallyClosed (residualStratum n b r) := by
  let d := (r + 2*(((n+1)/2)*(n-b)) + 1 - b)/2
  let e := (r+1 + 2*(((n+1)/2)*(n-b)) + 1 - b)/2
  let C := {x : Classes [1,n,2] | d ≤ indexDefect x ((n+1)/2)}
  let D := {x : Classes [1,n,2] | e ≤ indexDefect x ((n+1)/2)}
  have hc : IsClosed C := defect_closed _ _ _
  have hd : IsClosed D := defect_closed _ _ _
  have he : IsLocallyClosed (exactRank n b) :=
    exact_locallyClosed normalRank (normal_closed n 2) b
  have hu : residualStratum n b r = exactRank n b ∩ (C ∩ Dᶜ) := by
    ext x
    refine and_congr_right fun hx ↦ ?_
    change residualSize x = r ↔ d ≤ indexDefect x ((n+1)/2) ∧ ¬e ≤ indexDefect x ((n+1)/2)
    rw [← residual_test (r := r) hx,← residual_test (r := r+1) hx]
    omega
  rw [hu]
  exact he.inter (hc.isLocallyClosed.inter hd.isOpen_compl.isLocallyClosed)

theorem residual_arrow (x y : residualStratum n b r) : Arrow x.val y.val ↔ Arrow x y :=
  Moduli.locallyClosed_arrow (residual_locallyClosed _ _ _) x y

end FiniteHilbert.Segre.Kronecker
