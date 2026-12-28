import FiniteHilbert.PencilNormalRank
import FiniteHilbert.KroneckerActiveDimension
import FiniteHilbert.IndexLocusDimension

/-! Bound active dimension by normal rank with the sharp equality criterion. -/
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
variable {b : ℕ}

theorem Presents.active_bound (h : Presents L H x) :
    2 * activeDim x + r ≤ 3 * normalRank x := by
  have := (cost_lower L).1
  have := h.size
  have := h.normal
  have := h.active
  omega

theorem Presents.tight (h : Presents L H x) :
    2 * activeDim x + r = 3 * normalRank x ↔ ∀ k ∈ L, k ≤ 1 := by
  have := h.size
  have := h.normal
  have := h.active
  rw [← (cost_lower L).2]
  omega

theorem active_bound (x : Classes [1,n,2]) :
    activeDim x ≤ 3 * normalRank x / 2 := by
  obtain ⟨_,_,_,h⟩ := presentation x
  have := h.active_bound
  omega

theorem Presents.rank_eq (h : Presents L H x) : normalRank x = r + 2 * L.sum := by
  have := h.size
  have := h.normal
  have := cost_eq L
  omega

theorem rank_min (x : Classes [1,n,2]) : 2 ≤ normalRank x := by
  obtain ⟨L,r,H,h⟩ := presentation x
  rw [h.rank_eq]
  rcases h.output with ⟨k,hk,hp⟩ | hs
  · have := List.le_sum_of_mem hk
    omega
  obtain ⟨u,hu⟩ := h.extends_iff.mpr hs
  exact (regular_size hu.regular).trans (Nat.le_add_right _ _)

end FiniteHilbert.Segre.Kronecker
