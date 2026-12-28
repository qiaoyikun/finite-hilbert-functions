import FiniteHilbert.ConjugateProjection
import FiniteHilbert.GramEvaluation

/-! Conjugate a pencil and its determinant without choosing a Jordan basis. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.Parameters FiniteHilbert.SymSq FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Determinants

variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x : Classes [1,n,2]} {u : Vec n}
variable (σ : ℂ ≃+* ℂ)

theorem twisted_entries {q : ℕ} (A : Projection n q) (i j : Fin n) :
    tensor (twistProjection σ A) (basisVector i) (basisVector j) =
      twist σ _ (tensor A (basisVector i) (basisVector j)) := by
  change twistProjection σ A (SymSq.mul n _ _) = twist σ _ (A (SymSq.mul n _ _))
  rw [← twistProjection_apply,twist_mul,twist_basis,twist_basis]

theorem twisted_det (A : Projection n 2) (r s : ℂ) :
    detAt n (law (twistProjection σ A)) (σ r) (σ s) = σ (detAt n (law A) r s) := by
  rw [detAt,detAt,σ.map_det]
  congr 1
  ext i j
  rw [RingEquiv.mapMatrix_apply,Matrix.map_apply,Four.read_entry,Four.read_entry,
    twisted_entries]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,first,second,
    LinearMap.proj_apply,twist_apply,map_add,map_mul]

theorem twisted_leading (A : Projection n 2) :
    leading n (law (twistProjection σ A)) = σ (leading n (law A)) := by
  simpa only [detAt,leading,map_one,map_zero,one_smul,zero_smul,add_zero] using
    twisted_det σ A 1 0

end FiniteHilbert.Segre.Determinants
