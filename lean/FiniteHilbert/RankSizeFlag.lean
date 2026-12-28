import FiniteHilbert.InverseImageCodimension
import FiniteHilbert.RecoveredRadical

/-! Pull an orthogonal flag back to a pencil of normal-rank size. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}

theorem rank_size_flag (ha : Compression.Decomposition A L H)
    (hm : m + L.length = n) (f : Vec m →ₗ[ℂ] Vec n) :
    ∃ I J : Submodule ℂ (Vec m), J ≤ I ∧ L.sum ≤ finrank ℂ J ∧
      m ≤ finrank ℂ I + L.sum ∧
      ∀ x ∈ I, ∀ y ∈ J, tensor (pull A f LinearMap.id) x y = 0 := by
  obtain ⟨K,hk,hd,ho⟩ := recovered_radical ha
  let T := recoveredSpace A
  have hi : finrank ℂ T + L.sum = n := perp_dimension ha (by omega)
  refine ⟨T.comap f,K.comap f,Submodule.comap_mono hk,?_,?_,?_⟩
  · have hf := comap_bound f K
    rw [show finrank ℂ (Vec m) = m by simp [Vec],
      show finrank ℂ (Vec n) = n by simp [Vec]] at hf
    omega
  · have hf := comap_bound f T
    rw [show finrank ℂ (Vec m) = m by simp [Vec],
      show finrank ℂ (Vec n) = n by simp [Vec]] at hf
    omega
  intro x hx y hy
  rw [tensor_pull,LinearMap.id_apply,tensor_symm]
  exact ho ⟨f y,hy⟩ _ hx

end FiniteHilbert.Segre.Kronecker
