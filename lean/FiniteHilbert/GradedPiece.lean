import FiniteHilbert.ResidueProduct
import Mathlib.Algebra.Module.Torsion
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Residue-field coordinates on the graded pieces

The quotient of the ith power by the next is an actual vector space
over the residue field, including when there is no coefficient field.
-/

noncomputable section
open IsLocalRing
namespace FiniteHilbert.PrincipalLayer

variable {R : Type*} [CommRing R] [IsLocalRing R] {x : R} {d i : ℕ}

abbrev Piece (R : Type*) [CommRing R] [IsLocalRing R] (i : ℕ) :=
  (maximalIdeal R ^ i : Ideal R) ⧸
    (maximalIdeal R • ⊤ : Submodule R (maximalIdeal R ^ i : Ideal R))

scoped instance pieceModule : Module (ResidueField R) (Piece R i) :=
  inferInstanceAs (Module (R ⧸ maximalIdeal R) (Piece R i))

scoped instance tower : IsScalarTower R (ResidueField R) (Piece R i) :=
  inferInstanceAs (IsScalarTower R (R ⧸ maximalIdeal R) (Piece R i))

def symbol (R : Type*) [CommRing R] [IsLocalRing R] (i : ℕ) :
    (maximalIdeal R ^ i : Ideal R) →ₗ[R] Piece R i := Submodule.mkQ _

theorem symbol_eq_zero {a : (maximalIdeal R ^ i : Ideal R)} :
    symbol R i a = 0 ↔ a.val ∈ maximalIdeal R ^ (i+1) := by
  rw [symbol,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_top_iff,pow_succ']
  rfl

theorem symbol_eq {a b : (maximalIdeal R ^ i : Ideal R)} :
    symbol R i a = symbol R i b ↔ a.val-b.val ∈ maximalIdeal R ^ (i+1) := by
  rw [← sub_eq_zero,← map_sub,symbol_eq_zero]
  rfl

theorem symbol_smul (a : R) (y : (maximalIdeal R ^ i : Ideal R)) :
    residue R a • symbol R i y = symbol R i (a • y) := by
  rw [map_smul]
  exact IsScalarTower.algebraMap_smul (ResidueField R) _ _

private theorem exists_basis {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (hr : Module.finrank k V = 1) : ∃ v : V, ∀ w : V, ∃ c : k, c • v = w := by
  letI := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank k V by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  exact ⟨v,(finrank_eq_one_iff_of_nonzero' _ hv).mp hr⟩

/-- A single value of the Hilbert function suffices. The only finiteness
hypothesis concerns the starting ideal power. -/
theorem principal_of_rank_one (hf : (maximalIdeal R ^ d).FG)
    (hr : Module.finrank (ResidueField R) (Piece R d) = 1) :
    (maximalIdeal R ^ d).IsPrincipal := by
  obtain ⟨v,hv⟩ := exists_basis hr
  obtain ⟨u,rfl⟩ := (show Function.Surjective (symbol R d) from Submodule.mkQ_surjective _) v
  refine (Submodule.isPrincipal_iff _).mpr ⟨u.val,?_⟩
  change maximalIdeal R ^ d = Ideal.span {u.val}
  refine le_antisymm ?_
    ((Ideal.span_singleton_le_iff_mem _).mpr u.property)
  apply Submodule.le_of_le_smul_of_le_jacobson_bot hf (maximalIdeal_le_jacobson (⊥ : Ideal R))
  intro a ha
  obtain ⟨c,hc⟩ := hv (symbol R d ⟨a,ha⟩)
  obtain ⟨b,rfl⟩ := residue_surjective c
  rw [symbol_smul,eq_comm,symbol_eq,pow_succ'] at hc
  change a ∈ Ideal.span {u.val} ⊔ maximalIdeal R * maximalIdeal R ^ d
  exact Submodule.mem_sup.mpr ⟨b*u.val,Ideal.mem_span_singleton'.mpr ⟨_,rfl⟩,
    a-b*u.val,hc,add_sub_cancel _ _⟩

theorem of_rank_one (hd : 1 ≤ d) (hf : (maximalIdeal R ^ d).FG)
    (hr : Module.finrank (ResidueField R) (Piece R d) = 1)
    (hn : maximalIdeal R ^ (d+1) ≠ ⊥) :
    ∃ x : R, Generator x d :=
  exists_generator hd (principal_of_rank_one hf hr) hn

namespace Generator
variable (h : Generator x d)
include h

def basisVector (i : ℕ) : Piece R i := symbol R i ⟨x^i,Ideal.pow_mem_pow h.mem i⟩

theorem basisVector_ne (hi : d ≤ i) (hn : maximalIdeal R ^ i ≠ ⊥) :
    h.basisVector i ≠ 0 := by
  rw [basisVector,Ne,symbol_eq_zero]
  have hh := h.coefficient_zero hi hn 1
  simp only [one_mul,map_one,one_ne_zero,iff_false] at hh
  exact hh

theorem scalar_exists (hi : d ≤ i) (z : Piece R i) :
    ∃ c : ResidueField R, c • h.basisVector i = z := by
  obtain ⟨u,rfl⟩ := (show Function.Surjective (symbol R i) from Submodule.mkQ_surjective _) z
  have hu := (h.powers i hi).le u.property
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hu
  refine ⟨residue R a,?_⟩
  rw [basisVector,symbol_smul]
  exact congrArg (symbol R i) (Subtype.ext ha)

theorem rank_one (hi : d ≤ i) (hn : maximalIdeal R ^ i ≠ ⊥) :
    Module.finrank (ResidueField R) (Piece R i) = 1 :=
  (finrank_eq_one_iff_of_nonzero' _ (h.basisVector_ne hi hn)).mpr (h.scalar_exists hi)

/-- The chosen generator identifies each nonzero tail piece with the field. -/
def coordinates (hi : d ≤ i) (hn : maximalIdeal R ^ i ≠ ⊥) :
    ResidueField R ≃ₗ[ResidueField R] Piece R i :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (h.basisVector i))
    ⟨by
      intro a b he
      exact (smul_left_injective _ (h.basisVector_ne hi hn)) he,
    h.scalar_exists hi⟩

theorem coordinates_apply (hi : d ≤ i) (hn : maximalIdeal R ^ i ≠ ⊥)
    (a : ResidueField R) :
    h.coordinates hi hn a = a • h.basisVector i := rfl

end Generator
end FiniteHilbert.PrincipalLayer
