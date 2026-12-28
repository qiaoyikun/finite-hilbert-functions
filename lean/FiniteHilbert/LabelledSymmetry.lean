import FiniteHilbert.SymmetryLabels
import FiniteHilbert.RecognitionTheorem

/-!
# Counting isomorphisms of the dimension-labelled orders

The closed class alone suffices to decide whether an isomorphism
can preserve the dimension labels. If so, all isomorphisms do.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Symmetry

variable {H K : HF}

open Calculator

def Preserves (e : Classes H ≃o Classes K) :=
  ∀ a, dimensionsOf (e a) = dimensionsOf a

abbrev Labelled (H K : HF) := {e : Classes H ≃o Classes K // Preserves e}

theorem bottom_iff (r : Row H) (e : Classes H ≃o Classes K) :
    (orbitDimension (e r.smallestClass) = orbitDimension r.smallestClass ∧
      derivations (e r.smallestClass) = derivations r.smallestClass) ↔ H = K := by
  constructor
  · intro h
    exact Recognition.from_order r.finite ((r.closed_iff _).mpr rfl) e h.1.symm h.2.symm
  rintro rfl
  have h := labels r e r.smallestClass
  exact ⟨congrArg Dimensions.law h,congrArg Dimensions.derivations h⟩

theorem preserves_iff (r : Row H) (e : Classes H ≃o Classes K) : Preserves e ↔ H = K := by
  constructor
  · intro h
    exact (bottom_iff r e).mp ⟨congrArg Dimensions.law (h _),congrArg Dimensions.derivations (h _)⟩
  rintro rfl
  exact labels r e

theorem labelled_size (r : Row H) (K : HF) :
    Nat.card (Labelled H K) = if H = K then 2^rank r.orderShape else 0 := by
  split
  · subst K
    let f : Labelled H H ≃ (Classes H ≃o Classes H) :=
      { toFun := Subtype.val
        invFun := fun e ↦ ⟨e,labels r e⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr f).trans (size r)
  rename_i h
  haveI : IsEmpty (Labelled H K) := ⟨fun e ↦ h ((preserves_iff r e.val).mp e.property)⟩
  exact Nat.card_of_isEmpty

end FiniteHilbert.Symmetry
