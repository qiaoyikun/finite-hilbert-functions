import FiniteHilbert.PatternLevels
import FiniteHilbert.PathRank
import FiniteHilbert.FiniteFields

/-!
# The finite paths from a given source

The dimension of the code set plus the number of arrows is at
most the total drop. For a proper field of parameters of the source,
finiteness is equivalent to all vertices being defined over it.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {P : (Fin n → Classes H) → Prop}

variable {d δ : ℕ} {a : Classes H} {k : Subfield ℂ}

theorem finite_iff_zero_of_available (hp : Testable P) (hs : Preserved k P)
    (hk : Available k 1) :
    Finite {x // P x} ↔ ∀ x, P x → parameters k x = 0 := by
  have h := (positive_over hp hs).trans (and_iff_left hk)
  rw [← not_infinite_iff_finite,← h]
  simp only [not_exists,not_and,not_lt,Nat.le_zero]

theorem finite_iff_zero [Countable k] (hp : Testable P) (hs : Preserved k P) :
    Finite {x // P x} ↔ ∀ x, P x → parameters k x = 0 :=
  finite_iff_zero_of_available hp hs (available_countable k _)

theorem available_at_source (a : Classes H) :
    Available (classField k a) 1 ↔ classField k a ≠ ⊤ := by
  have he := fieldOf_ne_top_iff (k := classField k a) Set.finite_empty
  rw [(closed_iff _).mp inferInstance,trSize_empty,zero_add] at he
  exact he.symm

theorem paths_finite_iff_of_ne_top (ha : classField k a ≠ ⊤) (d δ : ℕ) :
    (pathsFrom a d δ).Finite ↔
      ∀ x ∈ pathsFrom a d δ, ∀ i, Descent.HasForm (classField k a) (x i) := by
  rw [← Set.finite_coe_iff,finite_iff_zero_of_available (testable_paths a d δ)
    (preserved_paths k a d δ) ((available_at_source a).mpr ha)]
  apply forall_congr'
  intro x
  refine forall_congr' fun _ ↦ ?_
  rw [parameters_zero]
  exact forall_congr' fun i ↦ (classField_le_iff_zero (base_le_classField k a)).symm.trans
    (classField_le_iff (base_le_classField k a))

theorem paths_finite_iff (k : Subfield ℂ) [Countable k] (a : Classes H) (d δ : ℕ) :
    (pathsFrom a d δ).Finite ↔
      ∀ x ∈ pathsFrom a d δ, ∀ i, Descent.HasForm (classField k a) (x i) :=
  paths_finite_iff_of_ne_top ((classField_ne_top_iff k a).mpr (available_countable k _)) d δ

def pathCodes (a : Classes H) (d δ : ℕ) := codeSet (fun x ↦ x ∈ pathsFrom a d δ)

theorem pathCodes_constructible (a : Classes H) (d δ : ℕ) :
    ConstructibleSet (pathCodes a d δ) := testable_codes.mp (testable_paths a d δ)

theorem path_spectrum (k : Subfield ℂ) (a : Classes H) (d δ r : ℕ) :
    natDim r ≤ affineDim (pathCodes a d δ) ∧ Available (classField k a) r ↔
      ∃ x ∈ pathsFrom a d δ, parameters (classField k a) x = r :=
  pattern_over (testable_paths a d δ) (preserved_paths k a d δ) _

theorem path_dimension_bound {r : ℕ} (hr : natDim r ≤ affineDim (pathCodes a d δ)) :
    r + d ≤ δ := by
  letI := prime_countable
  obtain ⟨x,hx,he⟩ := (path_spectrum ⊥ a d δ r).mp ⟨hr,available_countable _ _⟩
  exact he ▸ path_bound ⊥ hx

theorem path_rank_one (k : Subfield ℂ) (a : Classes H) (d δ : ℕ) :
    (∃ x ∈ pathsFrom a d δ, parameters (classField k a) x = 1) ↔
      (pathsFrom a d δ).Infinite ∧ classField k a ≠ ⊤ := by
  rw [← path_spectrum,positive_dimension_iff (pathCodes_constructible _ _ _),
    available_at_source]
  exact and_congr (codeSet_infinite.trans Set.infinite_coe_iff) Iff.rfl

theorem algebraic_paths (k : Subfield ℂ) (hi : (pathsFrom a d δ).Infinite) :
    Nonempty (↥{x ∈ pathsFrom a d δ | parameters (classField k a) x = 0} ≃ classField k a) :=
  zero_over (testable_paths a d δ) (preserved_paths k a d δ) (Set.infinite_coe_iff.mpr hi)

theorem unit_drop_paths (a : Classes H) (d : ℕ) : (pathsFrom a d d).Finite := by
  by_contra hi
  have hc : (pathCodes a d d).Infinite := codeSet_infinite.mpr (Set.infinite_coe_iff.mpr hi)
  have := path_dimension_bound ((positive_dimension_iff (pathCodes_constructible _ _ _)).mpr hc)
  omega

theorem one_extra_dimension (hi : (pathsFrom a d (d+1)).Infinite) :
    affineDim (pathCodes a d (d+1)) = natDim 1 := by
  have hc : (pathCodes a d (d+1)).Infinite := codeSet_infinite.mpr (Set.infinite_coe_iff.mpr hi)
  have hl := (positive_dimension_iff (pathCodes_constructible _ _ _)).mpr hc
  obtain ⟨r,hr⟩ := Fibers.affine_nat hc.nonempty
  have := path_dimension_bound hr.ge
  rw [hr,natDim_le_natDim] at hl
  exact hr.trans (congrArg natDim (by omega))

theorem path_alternative (H : HF) :
    ∃ N : ℕ, ∀ (a : Classes H) d δ, (pathsFrom a d δ).encard ≤ N ∨
      Nonempty (pathsFrom a d δ ≃ ℂ) := by
  obtain ⟨N,hN⟩ := uniform_path_bound H
  refine ⟨N,fun a d δ ↦ ?_⟩
  by_cases h : (pathsFrom a d δ).Finite
  · exact Or.inl (Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨h,hN a d δ h⟩)
  exact Or.inr (Testable.continuum (testable_paths a d δ) (Set.infinite_coe_iff.mpr h))

end FiniteHilbert.Diagrams
