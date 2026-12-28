import FiniteHilbert.UniqueRegularResidual
import FiniteHilbert.FiniteKroneckerTests
import FiniteHilbert.MatchDecompositions

/-! Classify all symmetric pairs with fixed outputs and with freely moving outputs. -/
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
variable {p : ℕ}

theorem ordered_iff (h : Compression.Decomposition A L H)
    (g : Compression.Decomposition B M R) :
    Congruent (tensor A) (tensor B) ↔ L.Perm M ∧ Congruent (tensor H) (tensor R) :=
  ⟨fun he ↦ ⟨indices_eq h g he,residual_eq h g he⟩,fun he ↦ match_lists h g he.1 he.2⟩

theorem fixed_output_iff (h : Compression.Decomposition A L H)
    (g : Compression.Decomposition B M R) (w : Vec 2 ≃ₗ[ℂ] Vec 2) :
    Congruent (outputs w (tensor A)) (tensor B) ↔
      L.Perm M ∧ Congruent (outputs w (tensor H)) (tensor R) :=
  ordered_iff (change_decomposition w h) g

theorem equivalent_iff (h : Compression.Decomposition A L H)
    (g : Compression.Decomposition B M R) :
    Equivalent (tensor A) (tensor B) ↔ L.Perm M ∧ Equivalent (tensor H) (tensor R) := by
  constructor
  · rintro ⟨w,he⟩
    obtain ⟨hp,hc⟩ := (fixed_output_iff h g w).mp he
    exact ⟨hp,w,hc⟩
  exact fun he ↦ lift_equivalence h g he.1 he.2

theorem output_defect (w : Vec 2 ≃ₗ[ℂ] Vec 2) (A : Projection n 2) (j : ℕ) :
    defect (outputs w (tensor A)) j = defect (tensor A) j := by
  obtain ⟨L,r,H,h⟩ := decomposition A
  exact (total_defect (change_decomposition w h) j).trans (total_defect h j).symm

end FiniteHilbert.Segre.Kronecker
