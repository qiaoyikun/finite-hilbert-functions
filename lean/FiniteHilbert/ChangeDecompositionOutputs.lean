import FiniteHilbert.KroneckerOutput

/-! Carry a full decomposition through one common change of outputs. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} (w : Vec 2 ≃ₗ[ℂ] Vec 2)

def change (w : Vec 2 ≃ₗ[ℂ] Vec 2) (A : Projection n 2) : Projection n 2 :=
  w.toLinearMap.comp A

theorem tensor_change (A : Projection n 2) : tensor (change w A) = outputs w (tensor A) := rfl

theorem change_regular (h : ¬ SingularPencil.Singular A) :
    ¬ SingularPencil.Singular (change w A) := by
  rw [singular_iff_nullity] at h ⊢
  intro hs
  apply h
  intro l hl
  obtain ⟨v,rfl⟩ := w.dualMap.surjective l
  exact hs v (fun hv ↦ hl (by rw [hv,map_zero]))

theorem change_split (h : SplitBlock A k H) : SplitBlock (change w A) k (change w H) := by
  have he := Congruent.outputs_eq w (split_iff.mp h)
  rw [outputs_orth] at he
  exact split_iff.mpr (he.trans ((output_block w k).sum (.refl _)))

theorem change_decomposition (h : Compression.Decomposition A L H) :
    Compression.Decomposition (change w A) L (change w H) := by
  induction h with
  | done hr => exact .done (change_regular w hr)
  | step hk _ ih => exact .step (change_split w hk) ih

end FiniteHilbert.Segre.Kronecker
