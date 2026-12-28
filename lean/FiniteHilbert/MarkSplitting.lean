import FiniteHilbert.MarkBlocks
import Mathlib.FieldTheory.Galois.Basic

/-! Splitting fields of products of the multiplicity factors. -/
noncomputable section
open HilbertModality hiding X
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments
open Parameters Descent
open scoped Classical
variable {d t m n : ℕ} {u : Vec d} {i j : Fin d} {z a b : ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d} {σ : ℂ ≃+* ℂ}
variable {P : ℕ → Prop} {c : Fin (d+1)}

open Polynomial

def markField (L : Subfield ℂ) (u : Vec d) (t : ℕ) (P : ℕ → Prop) : IntermediateField L ℂ :=
  IntermediateField.adjoin L (piece u t P : Set ℂ)

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L) (t : ℕ) (P : ℕ → Prop)

theorem markedOver_roots : (markedOver hL t P).rootSet ℂ = (piece u t P : Set ℂ) := by
  ext z
  rw [mem_rootSet,and_iff_right (markedOver_monic hL t P).ne_zero,markedOver_zero]
  exact mem_piece.symm

include hL in
theorem marked_splitting :
    IsSplittingField L (markField L u t P) (markedOver hL t P) := by
  unfold markField
  rw [← markedOver_roots hL]
  exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain _)

include hL

theorem markField_finite : FiniteDimensional L (markField L u t P) :=
  @IsSplittingField.finiteDimensional L (markField L u t P) _ _ _ _ (marked_splitting hL t P)

theorem markField_galois : IsGalois L (markField L u t P) := by
  letI := marked_splitting hL t P
  exact IsGalois.of_separable_splitting_field (markedOver_separable hL t P)

variable {t : ℕ}

theorem markField_degree (ht : Separates u t) (hu : IndependentSupport k u)
    (hK : L ≤ coefficientField k u) :
    Module.finrank L (markField L u t P) = ∏ c, (rootBlock u t P c).card.factorial := by
  have he := markedRoots_orbit hu ht hL hK (all_markedRoots u t P)
  have hf := markedRoots_finite ht (rootWeight (u := u) (t := t) (P := P))
  rw [← all_markedRoots_count ht P,← he,← conjugates_degree (he.symm ▸ hf)]
  exact congrArg (fun S : Set ℂ ↦ Module.finrank L (IntermediateField.adjoin L S))
    Subtype.range_coe.symm

end FiniteHilbert.Moments
