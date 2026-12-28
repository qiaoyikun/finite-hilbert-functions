import FiniteHilbert.IndependentCoordinates
import FiniteHilbert.IndependentRelation
import FiniteHilbert.KernelRows
import Mathlib.Algebra.CharZero.Infinite

/-! Select a finite family of rows from the kernels of the singular members. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

theorem frame_exists (hs : SingularPencil.Singular B) :
    ∃ (k : ℕ) (t : Vec k) (d : ℂ) (ξ : Fin k → Vec n) (z : Vec n)
      (β : Vec n →ₗ[ℂ] Vec k), Frame B t d ξ z β := by
  choose f hf he using fun s ↦ SingularPencil.singular_iff.mp hs (atSlope s)
  let φ (s : ℂ) := member (tensor B) first (f s)
  have hr (s y) : tensor B (f s) y = φ s y • ray s := ray_of_zero (he s y)
  obtain ⟨k,t,c,d,ht,hd,_,hi,hsum⟩ := independent_relation φ
  let b := fun i ↦ c i • φ (t i)
  refine ⟨k,t,d,fun i ↦ c i • f (t i),f d,LinearMap.pi b,ht,hd,hf d,
    coordinates_surjective hi,?_,?_⟩
  · intro i y
    rw [map_smul,LinearMap.smul_apply,hr,smul_smul]
    rfl
  intro y
  rw [hr,hsum,LinearMap.neg_apply,LinearMap.sum_apply]
  rfl

end FiniteHilbert.Segre.Compression
