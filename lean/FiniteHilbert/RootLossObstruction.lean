import FiniteHilbert.ClosedRootBounds
import FiniteHilbert.ResidualGrowth

/-! Each unit lost from the sum of the indices adds at least one to the residual root deficit. -/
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
variable {D : Blocks ℂ}

theorem root_loss (hx : Presents L H x) (hy : Presents M R y)
    (ha : SymSq.Fixed.Has H D) (hb : SymSq.Fixed.Has R N)
    (h : y ≤ x) (hn : normalRank x = normalRank y) :
    M.sum ≤ L.sum ∧ s = r + 2 * (L.sum - M.sum) ∧
    (rootsOf N).card ≤ (rootsOf D).card + (L.sum - M.sum) ∧
    r + (rootsOf N).card + (L.sum - M.sum) ≤ s + (rootsOf D).card := by
  obtain ⟨hd,he⟩ := residual_growth hx hy h hn
  have hm := max_roots_mono h hn
  rw [hx.max_roots ha,hy.max_roots hb] at hm
  exact ⟨hd,he,by omega,by omega⟩

end FiniteHilbert.Segre.Kronecker
