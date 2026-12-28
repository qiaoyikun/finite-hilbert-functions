import FiniteHilbert.KernelRows

/-! All the chosen kernel vectors lie in the common kernel of the independent rows. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

theorem Frame.last_zero (h : Frame B t d ξ z β) : β z = 0 := by
  funext i
  exact ray_separate (h.spare i).symm
    (((h.row i z).symm.trans (tensor_symm B _ _)).trans (h.last (ξ i)))

theorem Frame.off (h : Frame B t d ξ z β) {i j : Fin k} (hne : i ≠ j) :
    β (ξ i) j = 0 :=
  ray_separate (h.distinct.ne hne.symm)
    (((h.row j (ξ i)).symm.trans (tensor_symm B _ _)).trans (h.row i (ξ j)))

theorem Frame.row_zero (h : Frame B t d ξ z β) (i : Fin k) : β (ξ i) = 0 := by
  have hs : ∑ j, β (ξ i) j = 0 := by
    have hh := ray_separate (h.spare i)
      (((h.last (ξ i)).symm.trans (tensor_symm B _ _)).trans (h.row i z))
    exact neg_eq_zero.mp hh
  rw [Finset.sum_eq_single i (fun j _ hj ↦ h.off hj.symm) (by simp)] at hs
  funext j
  by_cases e : i = j
  · exact e ▸ hs
  exact h.off e

end FiniteHilbert.Segre.Compression
