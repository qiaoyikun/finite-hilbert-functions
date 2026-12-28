import FiniteHilbert.KroneckerBalance

/-! Evaluate the block on the coordinate vectors and the spare vector. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}

theorem leg_node (i : Fin k) :
    leg k (atSlope (nodes k i)) (basisVector i,0) = 0 := by
  funext j
  rw [leg_apply,atSlope_ray]
  by_cases he : j = i
  · simp [he]
  simp [basisVector,Pi.single_apply,he]

theorem leg_spare (k : ℕ) : leg k (atSlope k) (0,1) = 0 := by
  funext i
  rw [leg_apply,atSlope_ray,atSlope_ray]
  simp

theorem leg_first (p : Vec k × ℂ) (i : Fin k) : leg k first p i = p.1 i - p.2 := by
  rw [leg_apply,ray_first,ray_first,mul_one,mul_one]

theorem leg_basis (i : Fin k) : leg k first (basisVector i,0) = basisVector i := by
  funext j
  simp only [leg_first,sub_zero]

theorem basis_mem (i : Fin (min j k)) :
    basisVector (i.castLE (min_le_right j k)) ∈ LinearMap.range (balance k j) := by
  let a := i.castLE (min_le_left j k)
  let b := i.castLE (min_le_right j k)
  let p : LinearMap.ker (leg k (atSlope (nodes j a))) :=
    ⟨(basisVector b,0),leg_node b⟩
  exact ⟨Pi.single a p,(balance_single a p).trans (leg_basis b)⟩

end FiniteHilbert.Segre.Kronecker
