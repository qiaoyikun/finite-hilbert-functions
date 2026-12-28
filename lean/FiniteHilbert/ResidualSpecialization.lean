import FiniteHilbert.RegularDensity
import FiniteHilbert.SquareRestriction

/-! Specialize the residual pencil independently of the other summand. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

variable {n m r k : ℕ} {A : Projection n k} {B : Projection m k} {D : Projection r k}

theorem affine_arc {F : ℂ → Projection r k} (hf : Arc F) (C : Projection m k)
    (w : Vec m →ₗ[ℂ] Vec r) : Arc (fun t ↦ C + pull (F t) w LinearMap.id) := by
  intro x y i
  have he (t : ℂ) : tensor (C + pull (F t) w LinearMap.id) x y =
      tensor C x y + tensor (F t) (w x) (w y) := by
    change tensor C x y + tensor (pull (F t) w LinearMap.id) x y = _
    rw [tensor_pull,LinearMap.id_apply]
  simp only [he,Pi.add_apply]
  exact (ScalarCurve.const _).add (hf (w x) (w y) i)

theorem cut_residual {A : Projection n 2} (C : Projection m 2)
    (w : Vec m →ₗ[ℂ] Vec r) (S : Finset ℂ)
    (h : ∀ D : Projection r 2, RegularAway S D → Cut A (C + pull D w LinearMap.id))
    (D : Projection r 2) : Cut A (C + pull D w LinearMap.id) :=
  regularAway_induction S (fun H ↦ Cut A (C + pull H w LinearMap.id)) h
    (fun _ hf he ↦ cut_arc (affine_arc hf C w) he 0) D

end FiniteHilbert.Segre.Compression
