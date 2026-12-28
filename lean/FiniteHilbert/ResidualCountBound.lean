import FiniteHilbert.ExtendedFamily
import FiniteHilbert.RegularSupportStrata

/-! Bound the parameter count by the size left over after every singular block. -/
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

theorem regular_count (h : u ∉ SingularPencil.locus r) : count K u ≤ r - 3 := by
  obtain ⟨D,hd⟩ := (Segre.regular_iff _).mp h
  exact (support_bound K hd).trans (Nat.sub_le_sub_right (support_range hd).2 _)

theorem Presents.bound (h : Presents L H x) : count K x ≤ r - 3 := by
  by_cases hs : Function.Surjective H
  · obtain ⟨u,hu⟩ := h.extends_iff.mpr hs
    rw [hu.count_eq K]
    exact regular_count K hu.regular
  rw [h.zero K hs]
  exact Nat.zero_le _

theorem Presents.block_bound (h : Presents L H x) :
    count K x ≤ n - blockSize L - 3 := by
  have := h.size
  have := h.bound K
  omega

theorem singular_bound (hx : x ∈ SingularPencil.locus n) : count K x ≤ n - 4 := by
  obtain ⟨L,r,H,h⟩ := presentation x
  have hs := h.singular.mp hx
  have hd := h.size
  have hb := h.bound K
  cases L with
  | nil => exact (hs rfl).elim
  | cons k L =>
    rw [show blockSize (k :: L) = 2*k+1+blockSize L by simp [blockSize]] at hd
    omega

end FiniteHilbert.Segre.Kronecker
