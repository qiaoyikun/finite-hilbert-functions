import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Matroid.Rank.ENat
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Parameter fields of finite tuples of complex numbers

The rank is the size of a transcendence basis chosen from the entries.
The field includes all complex numbers algebraic over those entries.
-/

noncomputable section
open AlgebraicIndependent Cardinal
namespace FiniteHilbert.Parameters

variable (k : Subfield ℂ) {B C : Set ℂ} {z : ℂ}

/-- The relative algebraic closure of the field generated over k by B.
Algebraicity can equivalently be tested over the subring k[B]. -/
def fieldOf (B : Set ℂ) : Subfield ℂ where
  toSubring := (Subalgebra.algebraicClosure (Algebra.adjoin k B) ℂ).toSubring
  inv_mem' := by
    intro x hx
    change x⁻¹ ∈ Subalgebra.algebraicClosure (Algebra.adjoin k B) ℂ
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (IsAlgebraic.inv_iff.mpr
      ((Subalgebra.mem_algebraicClosure _ _).mp hx))

theorem mem_fieldOf : z ∈ fieldOf k B ↔ IsAlgebraic (Algebra.adjoin k B) z :=
  Subalgebra.mem_algebraicClosure _ _

theorem fieldOf_eq (B : Set ℂ) : (fieldOf k B : Set ℂ) = (matroid k ℂ).closure B :=
  matroid_closure_eq.symm

theorem subset_fieldOf (B : Set ℂ) : B ⊆ fieldOf k B := by
  rw [fieldOf_eq]
  exact (matroid k ℂ).subset_closure B (Set.subset_univ _)

theorem base_le (B : Set ℂ) : k ≤ fieldOf k B := by
  intro z hz
  apply (mem_fieldOf k).mpr
  exact isAlgebraic_algebraMap
    (⟨z,Subalgebra.algebraMap_mem (Algebra.adjoin k B) (⟨z,hz⟩ : k)⟩ : Algebra.adjoin k B)

theorem adjoin_countable [Countable k] (hB : B.Countable) :
    Countable (Algebra.adjoin k B) := by
  letI : Countable (IntermediateField.adjoin k B) :=
    mk_le_aleph0_iff.mp ((IntermediateField.cardinalMk_adjoin_le k B).trans
      (max_le (max_le (mk_le_aleph0_iff.mpr inferInstance) hB.le_aleph0) le_rfl))
  exact (Subalgebra.inclusion_injective
    (IntermediateField.algebra_adjoin_le_adjoin k B)).countable

theorem field_countable [Countable k] (hB : B.Countable) :
    (fieldOf k B : Set ℂ).Countable := by
  letI := adjoin_countable k hB
  exact (Algebraic.countable (Algebra.adjoin k B) ℂ).mono fun _ h ↦ (mem_fieldOf k).mp h

/-- Transcendence degree for finite sets of coordinates. -/
def trSize (B : Set ℂ) : ℕ := ((matroid k ℂ).eRk B).toNat

@[simp] theorem trSize_empty : trSize k ∅ = 0 := by simp [trSize]

private theorem finite_rank (hB : B.Finite) : (matroid k ℂ).eRk B ≠ ⊤ :=
  ((matroid k ℂ).eRk_le_encard B).trans_lt hB.encard_lt_top |>.ne

theorem trSize_le (hB : B.Finite) : trSize k B ≤ B.ncard :=
  ENat.toNat_le_toNat ((matroid k ℂ).eRk_le_encard _) hB.encard_lt_top.ne

theorem trSize_le_of_subset (hC : C.Finite) (h : B ⊆ fieldOf k C) :
    trSize k B ≤ trSize k C := by
  rw [fieldOf_eq] at h
  exact ENat.toNat_le_toNat (((matroid k ℂ).eRk_mono h).trans_eq
    ((matroid k ℂ).eRk_closure_eq C)) (finite_rank k hC)

theorem trSize_mono (hC : C.Finite) (h : B ⊆ C) : trSize k B ≤ trSize k C :=
  trSize_le_of_subset k hC (h.trans (subset_fieldOf k C))

theorem trSize_insert (hB : B.Finite) (z : ℂ) :
    trSize k (insert z B) ≤ trSize k B + 1 := by
  have h := ENat.toNat_le_toNat ((matroid k ℂ).eRk_insert_le_add_one z B)
    (ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (finite_rank k hB),by simp⟩).ne
  rwa [ENat.toNat_add (finite_rank k hB) (by simp), ENat.toNat_one] at h

theorem trSize_insert_eq (hB : B.Finite) (hz : z ∈ fieldOf k B) :
    trSize k (insert z B) = trSize k B :=
  le_antisymm (trSize_le_of_subset k hB (Set.insert_subset hz (subset_fieldOf k B)))
    (trSize_mono k (hB.insert z) (Set.subset_insert ..))

theorem trSize_insert_new (hB : B.Finite) (hz : z ∉ fieldOf k B) :
    trSize k (insert z B) = trSize k B + 1 := by
  have h : z ∈ (matroid k ℂ).E \ (matroid k ℂ).closure B :=
    ⟨Set.mem_univ _,by rwa [← fieldOf_eq]⟩
  rw [trSize,Matroid.eRk_insert_eq_add_one h,ENat.toNat_add (finite_rank k hB) (by simp),
    ENat.toNat_one,trSize]

theorem select_basis (hB : B.Finite) :
    ∃ S ⊆ B, S.Finite ∧ S.ncard = trSize k B ∧ fieldOf k S = fieldOf k B := by
  obtain ⟨S,h⟩ := (matroid k ℂ).exists_isBasis B (Set.subset_univ _)
  refine ⟨S,h.subset,hB.subset h.subset,congrArg ENat.toNat h.encard_eq_eRk,?_⟩
  exact SetLike.coe_injective (by rw [fieldOf_eq,fieldOf_eq,h.closure_eq_closure])

end FiniteHilbert.Parameters
