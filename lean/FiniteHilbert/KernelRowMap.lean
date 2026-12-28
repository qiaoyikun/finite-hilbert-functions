import FiniteHilbert.KernelRowIsotropy
import FiniteHilbert.CrossCombinations

/-! The selected rows and the final column give the cross terms on their span. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

def rowMap (ξ : Fin k → Vec n) (z : Vec n) : (Vec k × ℂ) →ₗ[ℂ] Vec n :=
  (combine ξ).comp (LinearMap.fst ℂ _ _) + (LinearMap.snd ℂ _ _).smulRight z

theorem rowMap_apply (p : Vec k × ℂ) : rowMap ξ z p = combine ξ p.1 + p.2 • z := rfl

theorem Frame.kills (h : Frame B t d ξ z β) (p : Vec k × ℂ) :
    β (rowMap ξ z p) = 0 := by
  change β ((∑ i, p.1 i • ξ i) + p.2 • z) = 0
  simp only [map_add,map_sum,map_smul,h.last_zero,h.row_zero,smul_zero,Finset.sum_const_zero,
    add_zero]

theorem Frame.map_row (h : Frame B t d ξ z β) (p : Vec k × ℂ) (y : Vec n) :
    tensor B (rowMap ξ z p) y = cross t d (β y) p.1 p.2 := by
  rw [rowMap_apply,map_add,LinearMap.add_apply,combine_left,map_smul,LinearMap.smul_apply,h.last]
  simp only [cross,h.row,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,neg_smul,smul_neg]
  simp only [smul_smul,mul_comm,sub_eq_add_neg]

theorem cross_basis (i : Fin k) (t : Vec k) (d : ℂ) (a : Vec k) (c : ℂ) :
    cross t d (basisVector i) a c = a i • ray (t i) - c • ray d := by
  rw [cross,Finset.sum_eq_single i]
  · simp [basisVector]
  · intro j _ hj
    simp [basisVector,Pi.single_apply,hj]
  simp

end FiniteHilbert.Segre.Compression
