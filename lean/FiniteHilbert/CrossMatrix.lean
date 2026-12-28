import FiniteHilbert.RayResolution

/-! Represent a symmetric matrix of pairs by the coordinates of the singular block. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

theorem cross_matrix (ht : Function.Injective t) (hd : ∀ i, d ≠ t i) (D : Fin k → Fin k → Vec 2)
    (hs : ∀ i j, D i j = D j i) :
    ∃ (a : Fin k → Vec k) (c : Vec k), ∀ i j, D i j =
      (a j i • ray (t i) - c j • ray d) + (a i j • ray (t j) - c i • ray d) := by
  let c (i) := diagonal_adjust (t i) d (D i i)
  let M (i j) := D i j + c i • ray d + c j • ray d
  have hm (i j) : M i j = M j i := by
    unfold M
    rw [hs i j,add_right_comm]
  refine ⟨fun j i ↦ component (t i) (t j) (M i j),c,fun i j ↦ ?_⟩
  have he : t i = t j → atSlope (t i) (M i j) = 0 := by
    intro h
    obtain rfl := ht h
    exact adjust_zero (hd i) (D i i)
  dsimp only
  rw [hm j i,sub_add_sub_comm,← resolve_rays he]
  unfold M
  abel

end FiniteHilbert.Segre.Compression
