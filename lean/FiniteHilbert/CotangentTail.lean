import FiniteHilbert.GradedPiece
import FiniteHilbert.Intrinsic
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Graded products on the cotangent space

Everything is intrinsic to the local ring. In particular no splitting
of the quotient to its residue field is chosen.
-/

noncomputable section
open IsLocalRing
namespace FiniteHilbert.PrincipalLayer

variable {R : Type*} [CommRing R] [IsLocalRing R] {x z : R} {d i : ℕ}

/-- Multiply representatives of any i cotangent vectors. -/
def product (f : Fin i → maximalIdeal R) : (maximalIdeal R ^ i : Ideal R) :=
  ⟨∏ j, (f j).val,by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      ScalarTail.prod_power Finset.univ (fun j ↦ (f j).property)⟩

namespace Generator

variable (h : Generator x d)
include h

def covector : CotangentSpace R →ₗ[ResidueField R] ResidueField R :=
  LinearMap.extendScalarsOfSurjective (R := R) residue_surjective
    ((maximalIdeal R • ⊤ : Submodule R (maximalIdeal R)).liftQ h.functional (by
      intro y hy
      apply LinearMap.mem_ker.mpr
      exact h.square_zero y (((maximalIdeal R).toCotangent_eq_zero y).mp
        ((Submodule.Quotient.mk_eq_zero _).mpr hy))))

theorem covector_apply (y : maximalIdeal R) :
    h.covector ((maximalIdeal R).toCotangent y) = h.functional y := rfl

theorem covector_onto : Function.Surjective h.covector := by
  intro a
  refine ⟨a • (maximalIdeal R).toCotangent ⟨x,h.mem⟩,?_⟩
  rw [map_smul,h.covector_apply,h.normalized,smul_eq_mul,mul_one]

theorem symbol_product (hi : d ≤ i) (hnext : maximalIdeal R ^ (d+1) ≠ ⊥)
    (f : Fin i → maximalIdeal R) :
    symbol R i (product f) =
      (∏ j, h.covector ((maximalIdeal R).toCotangent (f j))) • h.basisVector i := by
  obtain ⟨a,ha⟩ := residue_surjective (∏ j, h.functional (f j))
  simp only [h.covector_apply,← ha,basisVector,symbol_smul,symbol_eq]
  exact h.product_mod hi hnext f ha.symm

end Generator
end FiniteHilbert.PrincipalLayer
