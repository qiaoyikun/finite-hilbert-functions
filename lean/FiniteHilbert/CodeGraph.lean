import FiniteHilbert.FiniteSetGraph
import FiniteHilbert.ConstructibleMap
import FiniteHilbert.ClassCode

/-!
# A constructible realization of the set of isomorphism classes

The function on all bilinear laws is convenient for taking images
and inverse images. On the locus with Hilbert function H it takes a
table representing a to the coefficient tuple of a.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {a b : Classes H}
variable {x : Table H} {S : Set (Classes H)}

abbrev Coordinates (H : HF) := Box (radicalDim H) → ℂ

def tableCode (d : ℕ) : (LawIndex d → ℂ) → Box d → ℂ :=
  Codes.packed (fun x ↦ rel d x ∩ normalLocus d) (normal_section ⊥ d).finite
    (fun p ↦ p.1.val) (fun p ↦ p.2.val)

theorem tableCode_graph (d : ℕ) : ConstructibleMap (tableCode d) :=
  Codes.packed_graph (graph_cut (law_invariant ⊥ d).graph
    (normal_section ⊥ d).constructible) _ _ _

theorem tableCode_eq (hx : Encodes x a) : tableCode _ x = code a := by
  have he : rel _ x ∩ normalLocus _ = selectedTables a := by
    rw [rel_table ⊥ (encodes_iff_tables.mp hx)]
    rfl
  have hf : ((normal_section ⊥ _).finite x).toFinset = sample a := by
    ext y
    rw [Set.Finite.mem_toFinset,mem_sample,he]
  funext i
  rw [tableCode,Codes.packed,hf]
  rfl

theorem tableCode_image (S : Set (Classes H)) :
    tableCode _ '' (lawCoordinates '' Presentation.laws S) = code '' S := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,he⟩ := (tables_iff _ _).mp hx
    exact ⟨_,ha,(tableCode_eq he).symm⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,((encodes_rep a).mem_iff S).mpr ha,tableCode_eq (encodes_rep a)⟩

theorem code_constructible_iff :
    ConstructibleSet (code '' S) ↔ Constructible S := by
  constructor
  · intro h
    unfold Constructible
    convert (constructible_X H).inter ((tableCode_graph _).preimage h) using 1
    ext x
    rw [tables_iff]
    constructor
    · rintro ⟨a,ha,he⟩
      refine ⟨?_,a,ha,(tableCode_eq he).symm⟩
      obtain ⟨b,hb,_⟩ := he
      exact ⟨_,b.property,hb⟩
    rintro ⟨⟨b,hb,rfl⟩,a,ha,e⟩
    let u : Locus H := ⟨b,hb⟩
    have hu : ofLaw u = a := code_injective ((tableCode_eq (encodes_law u)).symm.trans e.symm)
    exact ⟨_,hu.symm ▸ ha,encodes_law u⟩
  intro h
  rw [← tableCode_image]
  exact (tableCode_graph _).image h


theorem code_range (H : HF) : ConstructibleSet (Set.range (code (H := H))) := by
  rw [← Set.image_univ,code_constructible_iff]
  exact constructible_classes H

end FiniteHilbert.Parameters
