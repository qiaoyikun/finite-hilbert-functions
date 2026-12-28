import FiniteHilbert.RegularComplement

/-! Replace just the residual pair, preserving all the original kernel rows. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {Y : Fin k → Vec n} {g : Dual ℂ (Vec n)}
variable {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
  {π w : Vec n →ₗ[ℂ] Vec r} {H : Projection r 2}

def remainderPair (B : Projection n 2) (ι : Vec r →ₗ[ℂ] Vec n) (π : Vec n →ₗ[ℂ] Vec r) :=
  B - pull (pull B ι LinearMap.id) π LinearMap.id

theorem remainder_apply (B : Projection n 2) (ι : Vec r →ₗ[ℂ] Vec n) (π : Vec n →ₗ[ℂ] Vec r)
    (H : Projection r 2) (x y) :
    tensor (remainderPair B ι π + pull H π LinearMap.id) x y =
      tensor B x y - tensor B (ι (π x)) (ι (π y)) + tensor H (π x) (π y) := by
  change tensor (remainderPair B ι π) x y + tensor (pull H π LinearMap.id) x y = _
  rw [remainderPair,tensor_sub_pull,tensor_pull,tensor_pull,LinearMap.id_apply,LinearMap.id_apply]

theorem Complement.replace (hp : Complement (rowMap ξ z) β P ι π) (B : Projection n 2)
    (H : Projection r 2) :
    pull (remainderPair B ι π + pull H π LinearMap.id) ι LinearMap.id = H := by
  apply hom_ext
  intro x y
  rw [← tensor_apply,← tensor_apply,tensor_pull,LinearMap.id_apply,remainder_apply,
    hp.section_eq,hp.section_eq,sub_self,zero_add]

theorem Frame.replace (h : Frame B t d ξ z β) (hp : Complement (rowMap ξ z) β P ι π)
    (H : Projection r 2) :
    Frame (remainderPair B ι π + pull H π LinearMap.id) t d ξ z β := by
  have he (x y) (hx : π x = 0) :
      tensor (remainderPair B ι π + pull H π LinearMap.id) x y = tensor B x y := by
    rw [remainder_apply,hx,map_zero,map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,
      sub_zero,add_zero]
  refine ⟨h.distinct,h.spare,h.nonzero,h.onto,?_,?_⟩
  · intro i y
    have hx : π (ξ i) = 0 := by
      simpa only [rowMap_apply,combine_basis,zero_smul,add_zero] using hp.kill (basisVector i,0)
    exact (he _ _ hx).trans (h.row i y)
  intro y
  have hz : π z = 0 := by
    simpa only [rowMap_apply,map_zero,one_smul,zero_add] using hp.kill (0,1)
  exact (he _ _ hz).trans (h.last y)

end FiniteHilbert.Segre.Compression
