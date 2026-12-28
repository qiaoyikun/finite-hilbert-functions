import FiniteHilbert.TerminalOneArrows
import FiniteHilbert.MarkedDiagramIso
import FiniteHilbert.OpenFieldModels

/-!
# The finite labelled remainder and its fields of definition

The order alone can forget a drop in dimension. For labelled diagrams,
also remove the classes below the largest orbit dimension.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
open FiniteHilbert.CofiniteDiagram
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {x b : Classes H}
include h hp

def regular (H : HF) := typical (Classes H) ∩ topLevel H

theorem finite_irregular : (regular H)ᶜ.Finite := by
  rw [regular,Set.compl_inter]
  exact (h.finite_exceptional hp).union (h.smaller_finite hp)

theorem open_regular : IsOpen (regular H) := (h.open_typical hp).inter (topLevel_open H)

theorem regular_models (k : Subfield ℂ) :
    Nonempty ({a : Classes H // a ∈ regular H ∧ Descent.HasForm k a} ≃ k) := by
  haveI : Infinite (Classes H) := not_finite_iff_infinite.mp
    fun he ↦ hp.not_lt (h.finite_iff.mp he)
  apply h.open_forms k inferInstance (h.open_regular hp)
  simpa using (h.finite_irregular hp).infinite_compl.nonempty

omit h hp in
theorem regular_twist {k : Subfield ℂ} {σ : ℂ ≃+* ℂ} (hf : Fixes k ∅ σ) :
    twistOrder σ H x ∈ regular H ↔ x ∈ regular H := by
  rw [regular,topLevel_eq,Set.mem_inter_iff,Set.mem_inter_iff,typical_map]
  exact and_congr_right fun _ ↦ (hf.dimension x).congr_left

theorem irregular_zero (k : Subfield ℂ) (hx : x ∉ regular H) : count k x = 0 := by
  rw [← classOrbit_finite_iff]
  apply (h.finite_irregular hp).subset
  rintro _ ⟨σ,hσ,rfl⟩ hx'
  exact hx ((regular_twist hσ).mp hx')

theorem irregular_form (k : Subfield ℂ) (hx : x ∉ regular H) :
    Descent.HasForm (fieldOf k ∅) x := (count_zero k x).mp (h.irregular_zero hp k hx)

/-- A single finite extension suffices for all exceptional vertices,
including the targets of every specialization arrow. -/
theorem irregular_field (k : Subfield ℂ) :
    ∃ E : IntermediateField k ℂ, FiniteDimensional k E ∧
      ∀ a : Classes H, a ∉ regular H → Descent.HasForm E a := by
  choose t ht using (fun a : Classes H ↦ selected_nonempty a)
  let B := ⋃ a ∈ (regular H)ᶜ, Set.range (t a)
  have hb : B.Finite := (h.finite_irregular hp).biUnion fun _ _ ↦ Set.finite_range _
  haveI := hb.to_subtype
  refine ⟨IntermediateField.adjoin k B,
    IntermediateField.finiteDimensional_adjoin ?_,fun a ha ↦ ?_⟩
  · intro z hz
    obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp hz
    have he := fieldOf_le_closed (base_le k ∅) (form_iff_code.mp (h.irregular_form hp k ha))
    exact ((mem_algebraic_iff k).mp (he (selected_over_closure k (ht a) hz))).isIntegral
  apply form_of_table (K := (IntermediateField.adjoin k B).toSubfield) (ht a).1
  exact fun _ hz ↦ IntermediateField.subset_adjoin k B (Set.mem_iUnion₂.mpr ⟨a,ha,hz⟩)

theorem generic_arrows (k : Subfield ℂ) (hx : 0 < count k x) (b : Classes H) :
    Arrow x b ↔ {a | Arrow a b}.Infinite := by
  have hr : x ∈ regular H := by_contra fun he ↦ hx.ne' (h.irregular_zero hp k he)
  exact (cover_iff hr.1).trans (h.one_incoming hp b).symm

end FiniteHilbert.Terminal.Shape
