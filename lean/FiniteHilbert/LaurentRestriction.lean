import FiniteHilbert.QuadraticSystemArc

/-! A simple pole produces an ordered limit when both negative coefficients vanish. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

variable {n m r k : ℕ} {A : Projection n k} {B : Projection m k} {D : Projection r k}

theorem cut_laurent (U W V : Vec m →ₗ[ℂ] Vec n)
    (hu : ∀ x y, tensor A (U x) (U y) = 0) (hw : ∀ x y, tensor A (U x) (W y) = 0)
    (he : ∀ x y, tensor B x y =
      tensor A (U x) (V y) + tensor A (U y) (V x) + tensor A (W x) (W y)) :
    Cut A B := by
  let F := fun f : Vec m →ₗ[ℂ] Vec n ↦ pull A f LinearMap.id
  refine cut_constant (F (W+V) - F W - F V) (F V) fun t ht ↦ ?_
  convert Cut.of_pull A (t⁻¹ • U + W + t • V) using 1
  apply hom_ext
  intro x y
  change tensor B x y + t • (tensor (F (W+V)) x y - tensor (F W) x y - tensor (F V) x y)
      + t^2 • tensor (F V) x y =
    tensor (F (t⁻¹ • U + W + t • V)) x y
  simp only [F,he,tensor_pull,LinearMap.id_apply,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,hu,hw,tensor_symm A (W x) (U y),tensor_symm A (V x) (U y)]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,Pi.sub_apply,smul_eq_mul]
  field_simp
  ring

end FiniteHilbert.Segre.Compression
