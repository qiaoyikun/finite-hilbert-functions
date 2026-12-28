import FiniteHilbert.OrthogonalDefectBound
import FiniteHilbert.BalancedIndexTests
import FiniteHilbert.KroneckerOrthogonal

/-! Show that the balanced defect bound forces all relations onto the chosen subspace. -/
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
variable {p : ℕ}
variable {c d : ℕ} {I J : Submodule ℂ U} {a : V →ₗ[ℂ] U}
variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]

theorem BalancedAt.excess_eq (hl : BalancedAt L k) (j : ℕ) :
    excess L j = j*L.length - L.sum := by
  rcases le_or_gt j k with h|h
  · have hz := (excess_zero_iff (L := L) (j := j)).mpr fun i hi ↦ h.trans (hl i hi).1
    have := excess_lower L j
    omega
  have := (excess_eq_iff (L := L) (j := j)).mpr fun i hi ↦ (hl i hi).2.trans h
  omega

theorem OrthogonalTo.sharp (h : OrthogonalTo F a I)
    (hi : finrank ℂ I + L.sum = finrank ℂ U) (ha : L.length+L.sum ≤ finrank ℂ V)
    (hin : Function.Injective a) (hl : BalancedAt L k) (hb : defect F j ≤ excess L j) :
    defect F j = excess L j ∧
      ∀ x ∈ relations F j, ∀ i, x i ∈ LinearMap.range a := by
  obtain ⟨J,hj,hd,hv⟩ := h.support hi ha hin j
  rw [← hl.excess_eq] at hd
  refine ⟨le_antisymm hb (hd.trans (Submodule.finrank_mono hj)),?_⟩
  rw [Submodule.eq_of_le_of_finrank_le hj (hb.trans hd)] at hv
  exact hv

theorem OrthogonalTo.perp (h : OrthogonalTo F a I) (hs : ∀ x y, F x y = F y x)
    (hi : finrank ℂ I + L.sum = finrank ℂ U) (ha : L.length+L.sum ≤ finrank ℂ V)
    (hin : Function.Injective a) (hl : BalancedAt L k)
    (hb : ∀ j ≤ p, defect F j ≤ excess L j) : I ≤ rowPerp F p := by
  intro x hx j hj u hu i
  obtain ⟨v,hv⟩ := (h.sharp hi ha hin hl (hb j hj)).2 u hu i
  rw [hs,← hv]
  exact h v x hx

end FiniteHilbert.Segre.Kronecker
