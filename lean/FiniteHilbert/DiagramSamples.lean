import FiniteHilbert.DiagramStrata
import FiniteHilbert.RepresentativeBounds

/-!
# One finite extension for representatives of all strata

Over an algebraic parameter tuple the complete invariants in a
finite fibre are algebraic. For every selected table, the relative
algebraic closure of its entries agrees with that of its invariant.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Diagrams.Family

variable {ι J : Type} {k : Subfield ℂ} {H : HF} (F : Family k ι J H)

/-- The parameters themselves and all entries of all selected tables. -/
def entries (u : ι → ℂ) :=
  Set.range u ∪ ⋃ a ∈ F.vertices u, ⋃ x ∈ selectedTables a, Set.range x

variable [Fintype ι] [Finite J]

theorem entries_finite (u : ι → ℂ) : (F.entries u).Finite :=
  (Set.finite_range u).union ((F.finite_vertices u).biUnion fun a _ ↦
    (selectedTables_finite a).biUnion fun _ _ ↦ Set.finite_range _)

theorem entries_le (u : ι → ℂ) : F.entries u ⊆ fieldOf k (Set.range u) := by
  refine Set.union_subset (subset_fieldOf _ _) ?_
  intro z hz
  obtain ⟨a,ha,hz'⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp hz'
  have hm := F.defined_vertices.stable.finite_values ((F.finite_vertices u).image _)
    (Set.mem_image_of_mem Parameters.code ha)
  have he := fieldOf_le hm
  rw [← classField_code,(selected_minimum k hx).classField_eq] at he
  exact he (subset_fieldOf _ _ h)

omit [Fintype ι] [Finite J] in
theorem entries_form {u : ι → ℂ} {L : Subfield ℂ} (h : F.entries u ⊆ L)
    {a : Classes H} (ha : a ∈ F.vertices u) : Descent.HasForm L a := by
  obtain ⟨x,hx⟩ := selected_nonempty a
  exact form_of_table hx.1 fun _ hz ↦ h (Or.inr
    (Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨x,hx,hz⟩⟩))

theorem common_samples :
    ∃ (L : IntermediateField k ℂ) (s : Set.range F.stratum → ι → ℂ),
      FiniteDimensional k L ∧ ∀ T,
        F.stratum (s T) = T.val ∧ F.entries (s T) ⊆ L ∧
          ∀ a ∈ F.vertices (s T), Descent.HasForm L a := by
  have h (T : Set.range F.stratum) :
      ∃ v, F.stratum v = T.val ∧ F.entries v ⊆ fieldOf k ∅ := by
    obtain ⟨u,hu⟩ := T.property
    obtain ⟨v,hv,he⟩ := F.algebraic u
    refine ⟨v,(F.stratum_eq.mpr he).symm.trans hu,(F.entries_le v).trans (fieldOf_le ?_)⟩
    rintro _ ⟨i,rfl⟩
    exact (mem_algebraic_iff k).mpr (hv i)
  choose s hs ha using h
  letI := F.finite_strata.to_subtype
  let B := ⋃ T, F.entries (s T)
  have hb : B.Finite := Set.finite_iUnion fun _ ↦ F.entries_finite _
  letI := hb.to_subtype
  let L := IntermediateField.adjoin k B
  refine ⟨L,s,IntermediateField.finiteDimensional_adjoin ?_,fun T ↦ ?_⟩
  · intro z hz
    obtain ⟨T,ht⟩ := Set.mem_iUnion.mp hz
    exact ((mem_algebraic_iff k).mp (ha T ht)).isIntegral
  have ht : F.entries (s T) ⊆ L.toSubfield :=
    (Set.subset_iUnion (fun T ↦ F.entries (s T)) T).trans (IntermediateField.subset_adjoin k B)
  exact ⟨hs T,ht,fun _ h ↦ F.entries_form ht h⟩

end FiniteHilbert.Diagrams.Family
