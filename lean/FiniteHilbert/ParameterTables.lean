import FiniteHilbert.ClassSystem

/-!
# All selected multiplication tables over a parameter value

Selected tables for distinct classes are disjoint, including at
exceptional parameters. The number of tables lies between the
number of classes and that number times the section bound.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Projection
namespace FiniteHilbert.Parameters.LinearParameters

variable {H : HF} {m : ℕ} (p : LinearParameters H m) (u : Fin m → ℂ)

def tables : Set (Table H) := ⋃ a ∈ p.fibre u, selectedTables a

theorem tables_finite : (p.tables u).Finite :=
  (p.finite u).biUnion (t := selectedTables) (fun a _ ↦ selectedTables_finite a)

theorem tables_bound :
    (p.tables u).ncard ≤ (p.fibre u).ncard * (lawSection (radicalDim H)).bound :=
  selected_union_bound (show (p.fibre u).Finite from p.finite u)

theorem tables_eq :
    p.tables = Codes.fibre (lawCoordinates '' X H ∩ normalLocus (radicalDim H))
      (values p.rows ∘ tableCode (radicalDim H)) := by
  funext v
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp hx
    have h := encodes_iff_tables.mpr hx.1
    refine ⟨⟨?_,hx.2⟩,?_⟩
    · obtain ⟨b,hb,_⟩ := h
      exact ⟨_,b.property,hb⟩
    rw [Function.comp_apply,tableCode_eq h]
    exact ha
  rintro ⟨⟨⟨b,hb,rfl⟩,hn⟩,he⟩
  let w : Locus H := ⟨b,hb⟩
  have hw := encodes_law w
  refine Set.mem_iUnion₂.mpr ⟨ofLaw w,?_,encodes_iff_tables.mp hw,hn⟩
  change values p.rows (tableCode _ (lawCoordinates w.val)) = v at he
  rw [tableCode_eq hw] at he
  exact he

theorem tables_defined : DefinedOver ⊥ (Fibers.graph p.tables) := by
  apply Stable.defined
  · intro σ hσ z hz
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp hz
    change p.project a = z ∘ Sum.inl at ha
    refine Set.mem_iUnion₂.mpr ⟨twistOrder σ H a,?_,selected_twist σ hx⟩
    exact (p.project_respects ⊥ σ hσ a).trans (congrArg (σ ∘ ·) ha)
  rw [p.tables_eq]
  exact Codes.fibre_graph ((constructible_X H).inter (normal_section ⊥ _).constructible)
    ((values_graph p.rows).comp (tableCode_graph _))

theorem class_codes :
    tableCode (radicalDim H) '' p.tables u = code '' p.fibre u := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨a,ha,(tableCode_eq (encodes_iff_tables.mpr h.1)).symm⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨x,hx⟩ := selected_nonempty a
  exact ⟨x,Set.mem_iUnion₂.mpr ⟨a,ha,hx⟩,tableCode_eq (encodes_iff_tables.mpr hx.1)⟩

theorem classes_le_tables : (p.fibre u).ncard ≤ (p.tables u).ncard := by
  rw [← Set.ncard_image_of_injective (p.fibre u) code_injective,← p.class_codes]
  exact Set.ncard_image_le (p.tables_finite u)


/-- A table lies over a unique class, since a multiplication law
determines the algebra up to isomorphism. -/
theorem tables_disjoint : (p.fibre u).PairwiseDisjoint selectedTables := by
  rw [Set.pairwiseDisjoint_iff]
  rintro a _ b _ ⟨x,hx,hy⟩
  exact (encodes_iff_tables.mpr hx.1).unique (encodes_iff_tables.mpr hy.1)

def tableEquiv : p.tables u ≃ (Σ a : p.fibre u, selectedTables a.val) :=
  Set.biUnionEqSigmaOfDisjoint (p.tables_disjoint u)

theorem tableEquiv_val (z : p.tables u) : ((p.tableEquiv u z).2).val = z.val := by
  obtain ⟨x,rfl⟩ := (p.tableEquiv u).symm.surjective z
  rw [Equiv.apply_symm_apply]
  rfl

theorem tables_count :
    letI := (show (p.fibre u).Finite from p.finite u).fintype
    (p.tables u).ncard = ∑ a : p.fibre u, (selectedTables a.val).ncard := by
  letI := (show (p.fibre u).Finite from p.finite u).fintype
  letI (a : p.fibre u) : Finite ↥(selectedTables a.val) := (selectedTables_finite _).to_subtype
  exact (Nat.card_congr (p.tableEquiv u)).trans Nat.card_sigma

end FiniteHilbert.Parameters.LinearParameters
