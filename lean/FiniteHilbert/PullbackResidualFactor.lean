import FiniteHilbert.FactoredRestrictionRank
import FiniteHilbert.InverseImageCodimension
import FiniteHilbert.RecoveredRadical

/-! Factor any pullback on the inverse image of the recovered space. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}
variable {q : I →ₗ[ℂ] Vec r} {D : Blocks ℂ} {d : ℕ}

theorem pullback_factor (ha : Compression.Decomposition A L H) (f : Vec m →ₗ[ℂ] Vec n) :
    ∃ (I : Submodule ℂ (Vec m)) (q : I →ₗ[ℂ] Vec r),
      m ≤ finrank ℂ I + L.sum ∧ FactorsOn (pull A f LinearMap.id) H q := by
  obtain ⟨q,_,_,_,he⟩ := recover_half ha
  let T := recoveredSpace A
  let I := T.comap f
  refine ⟨I,(q.comp f).domRestrict I,?_,?_⟩
  · have hi : finrank ℂ T + L.sum = n := perp_dimension ha (by omega)
    have hf := comap_bound f T
    rw [show finrank ℂ (Vec m) = m by simp [Vec],
      show finrank ℂ (Vec n) = n by simp [Vec]] at hf
    change m ≤ finrank ℂ (T.comap f) + L.sum
    omega
  intro x y
  rw [tensor_pull,LinearMap.id_apply]
  exact he _ x.property _ y.property

end FiniteHilbert.Segre.Kronecker
