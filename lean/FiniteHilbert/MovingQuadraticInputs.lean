import FiniteHilbert.QuadraticRestriction

/-! Test or restrict a quadratic law along polynomially moving input vectors. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Kronecker

variable {n m q a : ℕ} {A : Projection n q} {z : Law (n+q)}

def readTensor (n q : ℕ) (z : Law (n+q)) : Vec n →ₗ[ℂ] Vec n →ₗ[ℂ] Vec q :=
  (z.compl₁₂ (Quad.left n q) (Quad.left n q)).compr₂ (Quad.back n q)

theorem read_tensor (A : Projection n q) : readTensor n q (law A) = tensor A := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  change Quad.back n q (law A (Quad.left n q u) (Quad.left n q v)) = _
  rw [law_tensor,Quad.front_left,Quad.front_left,Quad.back_right]

theorem read_tensor_poly {u v : Law (n+q) → Vec n}
    (hu : ∀ i, PolyOn lawCoordinates (fun z ↦ u z i))
    (hv : ∀ i, PolyOn lawCoordinates (fun z ↦ v z i)) (k : Fin q) :
    PolyOn lawCoordinates (fun z ↦ readTensor n q z (u z) (v z) k) :=
  PolyOn.linear_apply (PolyOn.law_apply (β := fun z ↦ z) (PolyOn.coord _)
    (PolyOn.linear_apply hu (Quad.left n q)) (PolyOn.linear_apply hv (Quad.left n q)))
    (Quad.back n q) k

theorem moving_restriction {f : Law (n+q) → Vec m →ₗ[ℂ] Vec n}
    (hf : ∀ v i, PolyOn lawCoordinates (fun z ↦ f z v i)) (g : Vec q →ₗ[ℂ] Vec a)
    (i : LawIndex (m+a)) :
    PolyOn lawCoordinates (fun z ↦ lawCoordinates (restrictLaw (f z) g z) i) := by
  obtain ⟨x,y,k⟩ := i
  exact PolyOn.linear_apply (read_tensor_poly
    (hf (Quad.front m a (basisVector x))) (hf (Quad.front m a (basisVector y))))
    ((Quad.right m a).comp g) k

end FiniteHilbert.Segre.Kronecker
