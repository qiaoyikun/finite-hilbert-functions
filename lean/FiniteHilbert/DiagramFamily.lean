import FiniteHilbert.LabelledDiagram
import FiniteHilbert.GenericSize
import FiniteHilbert.FibrePatterns

/-!
# Parameter tests for a finite family of named parts

No uniform bound is required in the input. Finite fibres of a
constructible relation imply a common finite bound on their size.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters

theorem FiniteHilbert.Parameters.DefinedOver.iff_const {ι : Type} {k : Subfield ℂ}
    {S : Set (ι → ℂ)} (h : DefinedOver k S) (p : Prop) :
    DefinedOver k {z | z ∈ S ↔ p} := by
  by_cases hp : p
  · simpa [hp]
  simpa [hp] using h.compl

namespace FiniteHilbert.Diagrams

structure Family (k : Subfield ℂ) (ι J : Type) (H : HF) where
  parts : (ι → ℂ) → J → Set (Classes H)
  finite : ∀ u j, (parts u j).Finite
  defined : ∀ j, DefinedOver k (Fibers.graph fun u ↦ Parameters.code '' parts u j)

variable {ι J : Type} {k : Subfield ℂ} {H : HF} (F : Family k ι J H)

def Family.vertices (u : ι → ℂ) := ⋃ j, F.parts u j

theorem Family.finite_vertices [Finite J] (u : ι → ℂ) : (F.vertices u).Finite :=
  Set.finite_iUnion (F.finite u)

variable [Fintype ι] [Finite J]

theorem Family.defined_vertices :
    DefinedOver k (Fibers.graph fun u ↦ Parameters.code '' F.vertices u) := by
  convert DefinedOver.iUnion F.defined using 1
  ext z
  simp only [Fibers.graph,Set.mem_setOf_eq,Family.vertices,Set.image_iUnion,Set.mem_iUnion]

theorem Family.size (n : ℕ) : DefinedOver k {u | (F.vertices u).ncard = n} := by
  simpa only [Set.ncard_image_of_injective _ code_injective] using
    F.defined_vertices.size_test (fun u ↦ (F.finite_vertices u).image _) n

theorem Family.bounded : ∃ N, ∀ u, (F.vertices u).ncard ≤ N := by
  simpa only [Set.ncard_image_of_injective _ code_injective] using
    Uniform.finite_bound F.defined_vertices.constructible (fun u ↦ (F.finite_vertices u).image _)


theorem Family.realized {n : ℕ} (S : J → Set (Classes H)) (x : Fin n → Classes H) :
    DefinedOver k {u | ∃ y, labelCode (F.parts u) y = labelCode S x} := by
  let I := ι ⊕ CodeIndex H n
  let f (i : Fin n) (j : Box (radicalDim H)) : I := .inr (i,j)
  have hs : Preserved k (fun y ↦ code y = code x) :=
    fun σ _ y hy ↦ (pattern_twist σ y).trans hy
  have hv := (hs.code_stable.defined (testable_codes.mp (pattern_test x))).reindex
    (Sum.inr : CodeIndex H n → I)
  have he (i j) := ((F.defined j).reindex (Sum.elim Sum.inl (f i))).iff_const (x i ∈ S j)
  convert (hv.inter (DefinedOver.iInter fun i ↦ DefinedOver.iInter (he i))).project using 1
  ext u
  have hm (y : Fin n → Classes H) (i : Fin n) (j : J) :
      Parameters.code (y i) ∈ Parameters.code '' F.parts u j ↔ y i ∈ F.parts u j :=
    code_injective.mem_set_image
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨hc,hl⟩ := (label_eq _ _).mp h
    exact ⟨tupleCode y,⟨y,hc,rfl⟩,Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr
      fun j ↦ (hm y i j).trans (hl i j)⟩
  rintro ⟨z,⟨y,hy,hz⟩,h⟩
  change tupleCode y = z at hz
  subst z
  refine ⟨y,(label_eq _ _).mpr ⟨hy,fun i j ↦ ?_⟩⟩
  exact (hm y i j).symm.trans (Set.mem_iInter.mp (Set.mem_iInter.mp h i) j)

def Family.stratum (u : ι → ℂ) := {v | Nonempty (Labelled (F.parts u) (F.parts v))}

theorem Family.defined_stratum (u : ι → ℂ) : DefinedOver k (F.stratum u) := by
  letI := (F.finite_vertices u).fintype
  let x := (Fintype.equivFin (F.vertices u)).symm
  convert (F.size (F.vertices u).ncard).inter
    (F.realized (F.parts u) (fun i ↦ (x i).val)) using 1
  ext v
  exact labelled_iff x (F.finite_vertices v)

end FiniteHilbert.Diagrams
