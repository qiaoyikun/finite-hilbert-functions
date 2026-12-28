import FiniteHilbert.WitnessCompression
import FiniteHilbert.LimitCompressionBound
import FiniteHilbert.ResidualChoice
import FiniteHilbert.ResidualGrowth

/-! An increase of the residual size at fixed rank forces a multiple root. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}
variable {x y : Classes [1,n,2]}
variable {s : ℕ} {R : Projection s 2} {M P : List ℕ} {u : Classes [1,s,2]}

theorem residual_support_bound (hx : Presents L H x) (hy : Presents M R y)
    (hs : SymSq.Fixed.Has R N) (hn : normalRank x = normalRank y) (hle : y ≤ x) :
    (rootsOf N).card + L.sum ≤ s + M.sum := by
  obtain ⟨Z,hz,h⟩ := hy
  have hy' : Presents M R y := ⟨Z,hz,h⟩
  obtain ⟨f,D,⟨g,hg⟩,hb⟩ := witness_compression h hs hy'.normal
  have hm := rank_min y
  have ho := support_obstruction hx (hn ▸ hx.normal) hm hle hz g hg
  have := hy'.rank_eq
  omega

theorem no_growth_simple (hx : Presents L H x) (hy : Extends M u y)
    (hs : u ∈ Determinants.stratum s s) (hn : normalRank x = normalRank y) (hle : y ≤ x) :
    r = s ∧ L.sum = M.sum := by
  obtain ⟨N,⟨R,h,hr,hN⟩,hc⟩ := hs
  have hy' := hy.present hr
  have hb := residual_support_bound hx hy' (N := N) ⟨h,hN⟩ hn hle
  obtain ⟨ha,he⟩ := residual_growth hx hy' hle hn
  omega

end FiniteHilbert.Segre.Kronecker
