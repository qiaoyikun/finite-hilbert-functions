import FiniteHilbert.ChangeKernelSlope

/-! Kernel vectors cannot sum to a vector in the spare kernel. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

theorem FreeRows.spare_sum (hf : FreeRows B t) (hd : ∀ i, d ≠ t i)
    (he : ∀ i, member (tensor B) (atSlope (t i)) (ξ i) = 0)
    (hs : member (tensor B) (atSlope d) (∑ i, ξ i) = 0) (j : Fin k) : ξ j = 0 := by
  have hr : member (tensor B) first (∑ i, (t i-d) • ξ i) = 0 := by
    rw [map_sum] at hs
    rw [map_sum,← hs]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).trans (row_at (he i) d).symm
  have hz := hf (fun i ↦ (t i-d) • ξ i) (fun i ↦ by rw [map_smul,he,smul_zero]) hr j
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hd j).symm)

end FiniteHilbert.Segre.Compression
