import FiniteHilbert.IntrinsicKroneckerBlock

/-! An invertible change of the two outputs is absorbed on every singular block. -/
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

def outputs (w : Vec 2 ≃ₗ[ℂ] Vec 2) (F : PairMap U) : PairMap U :=
  F.compr₂ w.toLinearMap

theorem outputs_apply (x y : U) : outputs w F x y = w (F x y) := rfl

theorem output_nullity (F : PairMap U) (l : Dual ℂ (Vec 2)) :
    nullity (outputs w F) l = nullity F (w.dualMap l) := rfl

theorem output_block (k : ℕ) : Congruent (outputs w (block k)) (block k) := by
  refine intrinsic_block (fun x y ↦ congrArg w (block_symm x y)) (chain_dim k) ?_
  intro l hl
  rw [output_nullity]
  exact block_nullity k ((map_ne_zero_iff w.dualMap w.dualMap.injective).mpr hl)

theorem Congruent.outputs_eq (h : Congruent F G) :
    Congruent (outputs w F) (outputs w G) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun x y ↦ congrArg w (he x y)⟩

theorem outputs_orth (F : PairMap U) (G : PairMap V) :
    outputs w (orth F G) = orth (outputs w F) (outputs w G) :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ map_add w _ _

end FiniteHilbert.Segre.Kronecker
