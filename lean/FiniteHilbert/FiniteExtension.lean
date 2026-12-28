import FiniteHilbert.ParameterSpectrum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.Integral

/-!
# Finite extensions define any finite collection of algebraic classes

The field in the parameter count is exactly the relative algebraic
closure of k(B) in ℂ. At level zero, every class admits a radical table
over a finite extension. A finite list of these extensions suffices
for any finite collection of classes.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable (k : Subfield ℂ) {H : HF} {B : Set ℂ} {z : ℂ}

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem mem_field_iff :
    z ∈ fieldOf k B ↔ IsAlgebraic (IntermediateField.adjoin k B) z :=
  (mem_fieldOf k).trans (IsFractionRing.isAlgebraic_iff _ _ _)

theorem mem_algebraic_iff : z ∈ fieldOf k ∅ ↔ IsAlgebraic k z := by
  rw [mem_fieldOf, Algebra.adjoin_empty]
  exact Subalgebra.isAlgebraic_bot_iff (algebraMap k ℂ).injective

theorem fieldOf_mono : Monotone (fieldOf k) := by
  intro S T h
  change (fieldOf k S : Set ℂ) ⊆ (fieldOf k T : Set ℂ)
  rw [fieldOf_eq,fieldOf_eq]
  exact (AlgebraicIndependent.matroid k ℂ).closure_mono h

theorem trSize_zero_iff (hb : B.Finite) : trSize k B = 0 ↔ B ⊆ fieldOf k ∅ := by
  constructor
  · intro h
    obtain ⟨S,_,hs,hn,hf⟩ := select_basis k hb
    rw [(Set.ncard_eq_zero hs).mp (hn.trans h)] at hf
    rw [hf]
    exact subset_fieldOf _ _
  intro h
  exact Nat.eq_zero_of_le_zero ((trSize_le_of_subset k Set.finite_empty h).trans_eq (trSize_empty k))

theorem count_zero_table {a : Classes H} (h : count k a = 0) :
    ∃ x ∈ tablesOf a, ∀ i, IsAlgebraic k (x i) := by
  obtain ⟨x,hx,he⟩ := (count_isLeast k a).1
  have hx' := (trSize_zero_iff k (Set.finite_range x)).mp (he.trans h)
  exact ⟨x,hx,fun i ↦ (mem_algebraic_iff k).mp (hx' (Set.mem_range_self i))⟩

theorem zero_countable [Countable k] (H : HF) :
    Countable {a : Classes H // count k a = 0} := by
  haveI : Countable (fieldOf k ∅) :=
    (field_countable k Set.countable_empty).to_subtype
  let e := Equiv.subtypeEquivRight (count_zero (H := H) k)
  exact @Function.Injective.countable _ _ (Descent.countable_forms (fieldOf k ∅) H) _ e.injective

theorem common_extension {U : Set (Classes H)} (hu : U.Finite)
    (ha : ∀ a ∈ U, count k a = 0) :
    ∃ L : IntermediateField k ℂ, FiniteDimensional k L ∧ ∀ a ∈ U, Descent.HasForm L a := by
  choose f hf ht using fun a : U ↦ count_zero_table k (ha a a.property)
  letI := hu.to_subtype
  let T := ⋃ a : U, Set.range (f a)
  have hfT : T.Finite := Set.finite_iUnion fun _ ↦ Set.finite_range _
  letI := hfT.to_subtype
  let L := IntermediateField.adjoin k T
  refine ⟨L,IntermediateField.finiteDimensional_adjoin ?_,?_⟩
  · intro z hz
    obtain ⟨a,i,rfl⟩ := Set.mem_iUnion.mp hz
    exact (ht a i).isIntegral
  intro a h
  have hs : Set.range (f ⟨a,h⟩) ⊆ L.toSubfield := fun _ hz ↦
    IntermediateField.subset_adjoin k T (Set.mem_iUnion.mpr ⟨⟨a,h⟩,hz⟩)
  exact form_of_table (hf ⟨a,h⟩) hs

end FiniteHilbert.Parameters
