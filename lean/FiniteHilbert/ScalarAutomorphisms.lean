import FiniteHilbert.ScalarFactors
import FiniteHilbert.ScalarClassification

/-!
# The exceptional involution and the independent permutations of exact cells
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms hiding bottom
open BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}
variable (he : n+2 < e) (hf : n+2 < f) {x y : vertices k n e}
variable {p : Equiv.Perm ℕ}
open Presentation
variable {I : Finset ℕ}


def trivialChoices (hn : n ≠ 2) : Unique (Choices n) where
  default := ⟨Equiv.refl _,.inl rfl⟩
  uniq p := Subtype.ext (p.property.resolve_right fun h ↦ hn h.1)

def binaryChoices : Choices 2 ≃ Bool where
  toFun x := decide (x.val 1 = 2)
  invFun
    | false => ⟨Equiv.refl _,.inl rfl⟩
    | true => ⟨Equiv.swap 1 2,.inr ⟨rfl,rfl⟩⟩
  left_inv := by
    rintro ⟨_,rfl|⟨_,rfl⟩⟩ <;> rfl
  right_inv := by intro x; cases x <;> decide

theorem permutations (k K : Subfield ℂ) (p : Equiv.Perm ℕ) :
    (∃ q : vertices k n e ≃o vertices K n f, action he hf q = p) ↔
      Allowed n p ∧ (n ≤ 2 ∨ Nonempty (k ≃ K)) := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨restrict he hf q,((Projection.classification he hf k K).mp ⟨q⟩).2⟩
  rintro ⟨hp,h⟩
  obtain ⟨q⟩ := (Projection.classification he hf k K).mpr ⟨rfl,h⟩
  let v := factors he hf k K
  let z : Choices n × Fibres he hf k K := (⟨p,hp⟩,(v q).2)
  exact ⟨v.symm z,congrArg (fun x ↦ x.1.val) (v.apply_symm_apply z)⟩

def independent (hn : n ≠ 2) (k K : Subfield ℂ) :
    (vertices k n e ≃o vertices K n f) ≃ Fibres he hf k K :=
  letI := trivialChoices hn
  (factors he hf k K).trans (Equiv.uniqueProd _ _)

def few (hn : n ≤ 2) (k K : Subfield ℂ) :
    (vertices k n e ≃o vertices K n f) ≃ Choices n := by
  let q := ((Projection.classification he hf k K).mpr ⟨rfl,.inl hn⟩).some
  letI : Unique (Fibres he hf k K) := {
    default := (factors he hf k K q).2
    uniq m := by
      funext J
      apply Equiv.ext
      intro a
      exact (small_subsingleton hf hn K J).elim _ _ }
  exact (factors he hf k K).trans (Equiv.prodUnique _ _)

def oneIso (hn : n ≤ 1) (k K : Subfield ℂ) :
    (vertices k n e ≃o vertices K n f) ≃ Unit :=
  letI := trivialChoices (show n ≠ 2 by omega)
  (few he hf (by omega) k K).trans (Equiv.ofUnique _ _)

def twoIsos (he : 2+2 < e) (hf : 2+2 < f) (k K : Subfield ℂ) :
    (vertices k 2 e ≃o vertices K 2 f) ≃ Bool :=
  (few he hf le_rfl k K).trans binaryChoices

end FiniteHilbert.LongScalar.Exact
