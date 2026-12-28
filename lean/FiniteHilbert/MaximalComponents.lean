import FiniteHilbert.Noetherian
import FiniteHilbert.Saturated

/-!
# Irreducible components of arbitrary unions with finitely many maximal orbits

The union itself can have infinitely many orbits. The converse uses
Noetherianity, so it still applies in positive modality.
-/

noncomputable section
open HilbertModality Topology
namespace FiniteHilbert.Moduli

variable {H : HF} {S : Set (Classes H)}

theorem relative_closure (a : S) : closure {a} = Set.Iic a := by
  ext b
  rw [← specializes_iff_mem_closure,← IsInducing.subtypeVal.specializes_iff,specializes_iff]
  rfl

theorem relative_above (a : S) : ∃ b : S, IsMax b ∧ a ≤ b := by
  letI := ascending H
  letI : WellFoundedGT S := (show StrictMono (Subtype.val : S → Classes H) from
    fun _ _ h ↦ h).wellFoundedGT
  obtain ⟨b,hb,hm⟩ := wellFounded_gt.has_min (Set.Ici a) ⟨a,le_refl a⟩
  exact ⟨b,isMax_iff_forall_not_lt.mpr fun c h ↦ hm c (le_trans hb h.le) h,hb⟩

theorem relative_irreducible (a : S) : IsIrreducible (Set.Iic a) := by
  rw [← relative_closure]
  exact isIrreducible_singleton.closure

theorem relative_max (a : S) (ha : Set.Iic a ∈ irreducibleComponents S) : IsMax a :=
  fun _ h ↦ Set.Iic_subset_Iic.mp
    (ha.2 (relative_irreducible _) (Set.Iic_subset_Iic.mpr h))

theorem relative_in_max [Finite {a : S // IsMax a}] {U : Set S} (h : IsIrreducible U) :
    ∃ a : S, IsMax a ∧ U ⊆ Set.Iic a := by
  classical
  let F : {a : S // IsMax a} → Set S := fun a ↦ Set.Iic a.val
  have hf := Set.finite_range F
  obtain ⟨V,hV,hU⟩ := isIrreducible_iff_sUnion_isClosed.mp h hf.toFinset (by
    intro V hv
    obtain ⟨a,rfl⟩ := hf.mem_toFinset.mp hv
    rw [show F a = Set.Iic a.val from rfl,← relative_closure]
    exact isClosed_closure) (by
      intro b _
      obtain ⟨a,ha,hba⟩ := relative_above b
      exact Set.mem_sUnion.mpr ⟨_,hf.mem_toFinset.mpr ⟨⟨a,ha⟩,rfl⟩,hba⟩)
  obtain ⟨a,rfl⟩ := hf.mem_toFinset.mp hV
  exact ⟨a.val,a.property,hU⟩

theorem relative_component_iff [Finite {a : S // IsMax a}] (a : S) :
    Set.Iic a ∈ irreducibleComponents S ↔ IsMax a := by
  refine ⟨relative_max a,fun ha ↦ ⟨relative_irreducible a,?_⟩⟩
  intro U hU h
  obtain ⟨b,_,hb⟩ := relative_in_max hU
  exact hb.trans (Set.Iic_subset_Iic.mpr (ha (Set.Iic_subset_Iic.mp (h.trans hb))))

def maximalComponents (S : Set (Classes H)) [Finite {a : S // IsMax a}] :
    {a : S // IsMax a} ≃ ↥(irreducibleComponents S) := by
  let f : {a : S // IsMax a} → ↥(irreducibleComponents S) :=
    fun a ↦ ⟨Set.Iic a.val,(relative_component_iff a.val).mpr a.property⟩
  refine Equiv.ofBijective f ⟨fun _ _ he ↦ Subtype.ext
    (Set.Iic_injective (congrArg Subtype.val he)),?_⟩
  rintro ⟨U,h⟩
  obtain ⟨a,ha,hu⟩ := relative_in_max h.1
  exact ⟨⟨a,ha⟩,Subtype.ext (Set.Subset.antisymm (h.2 (relative_irreducible a) hu) hu)⟩

theorem finite_maxima_iff (S : Set (Classes H)) :
    Finite {a : S // IsMax a} ↔
      ∀ U ∈ irreducibleComponents S, ∃ a : S, closure {a} = U := by
  constructor
  · intro h U hU
    obtain ⟨a,_,ha⟩ := relative_in_max hU.1
    exact ⟨a,(relative_closure a).trans (Set.Subset.antisymm
      (hU.2 (relative_irreducible _) ha) ha)⟩
  intro h
  choose f hf using fun U : ↥(irreducibleComponents S) ↦ h U.val U.property
  letI := (components_finite S).to_subtype
  have he (a : {a : S // IsMax a}) : a.val ∈ Set.range f := by
    let U : ↥(irreducibleComponents S) :=
      ⟨irreducibleComponent a.val,irreducibleComponent_mem_irreducibleComponents _⟩
    have ha : a.val ∈ U.val := mem_irreducibleComponent
    rw [← hf U,relative_closure] at ha
    exact ⟨U,le_antisymm (a.property ha) ha⟩
  exact Finite.of_injective (fun a ↦ (⟨a.val,he a⟩ : ↥(Set.range f)))
    (fun _ _ e ↦ Subtype.ext (congrArg (fun t : ↥(Set.range f) ↦ t.val) e))

end FiniteHilbert.Moduli
