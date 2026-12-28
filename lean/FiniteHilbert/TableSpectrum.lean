import FiniteHilbert.MinimumTable

/-!
# All transcendence degrees of tables in one orbit

The smaller endpoint is the parameter count of the class.
The upper bound adds the dimension of the orbit, with a further
restriction from the transcendence degree of ℂ over the base.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {k : Subfield ℂ} {a : Classes H} {x : Table H} {n : ℕ}

/-- The upper endpoint before imposing the ambient transcendence degree. -/
def tableMax (k : Subfield ℂ) (a : Classes H) := count k a + orbitDimension a

theorem table_dim (a : Classes H) :
    affineDim (tablesOf a) = natDim (orbitDimension a) := by
  rw [tablesOf_eq]
  exact orbitDimension_spec a

variable (k : Subfield ℂ)

theorem table_increments_over {B : Set ℂ} (hB : B.Finite)
    (ha : ∃ x ∈ tablesOf a, Set.range x ⊆ B) (n : ℕ) :
    n ≤ orbitDimension a ∧ Available k (trSize k B + n) ↔
      ∃ y ∈ tablesOf a, rankAt k B y = n := by
  obtain ⟨x,hx,he⟩ := ha
  have hr := law_invariant k (radicalDim H)
  have hs : Stable k B (rel (radicalDim H) x) :=
    fun σ hσ ↦ hr.over_point x σ (hσ.mono he)
  have ht := hs.truncated hB (hr.fiber x) n
  rwa [rel_table k hx,table_dim,natDim_le_natDim] at ht

theorem relative_table_over (hx : x ∈ tablesOf a) (n : ℕ) :
    n ≤ orbitDimension a ∧ Available k (trSize k (Set.range x) + n) ↔
      ∃ y ∈ tablesOf a, rankAt k (Set.range x) y = n :=
  table_increments_over k (Set.finite_range x) ⟨x,hx,Set.Subset.rfl⟩ n

theorem table_over (a : Classes H) (n : ℕ) :
    (∃ y ∈ tablesOf a, trSize k (Set.range y) = n) ↔
      n ∈ Set.Icc (count k a) (tableMax k a) ∧ Available k n := by
  obtain ⟨x,hx⟩ := minimum_table k a
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_,trSize_available k (Set.finite_range y)⟩
    rw [← hx.add_rankAt hy]
    exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left
      ((relative_table_over k hx.mem _).mpr ⟨y,hy,rfl⟩).1 _⟩
  rintro ⟨⟨h1,h2⟩,hav⟩
  unfold tableMax at h2
  obtain ⟨y,hy,he⟩ := (relative_table_over k hx.mem (n - count k a)).mp
    ⟨by omega,by rwa [hx.rank,Nat.add_sub_of_le h1]⟩
  exact ⟨y,hy,by rw [← hx.add_rankAt hy,he,Nat.add_sub_of_le h1]⟩

variable [Countable k]

theorem table_increments {B : Set ℂ} (hB : B.Finite)
    (ha : ∃ x ∈ tablesOf a, Set.range x ⊆ B) (n : ℕ) :
    n ≤ orbitDimension a ↔ ∃ y ∈ tablesOf a, rankAt k B y = n := by
  rw [← table_increments_over k hB ha, and_iff_left (available_countable k _)]

theorem relative_table_spectrum (hx : x ∈ tablesOf a) (n : ℕ) :
    n ≤ orbitDimension a ↔ ∃ y ∈ tablesOf a, rankAt k (Set.range x) y = n :=
  table_increments k (Set.finite_range x) ⟨x,hx,Set.Subset.rfl⟩ n

theorem table_spectrum (a : Classes H) (n : ℕ) :
    (∃ y ∈ tablesOf a, trSize k (Set.range y) = n) ↔
      n ∈ Set.Icc (count k a) (tableMax k a) := by
  rw [table_over k a, and_iff_left (available_countable k _)]

theorem tableMax_isGreatest (a : Classes H) :
    IsGreatest {n | ∃ x ∈ tablesOf a, trSize k (Set.range x) = n} (tableMax k a) :=
  ⟨(table_spectrum k _ _).mpr ⟨Nat.le_add_right _ _,le_rfl⟩,
    fun n hn ↦ ((table_spectrum k a n).mp hn).2⟩

end FiniteHilbert.Parameters
