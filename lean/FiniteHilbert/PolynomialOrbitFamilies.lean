import FiniteHilbert.CodeGraph

/-! Constructibility from a family of representatives without a choice of normal forms. -/
noncomputable section
open HilbertModality FiniteHilbert.Parameters FiniteHilbert.Moduli
namespace FiniteHilbert.Segre.Determinants

theorem constructible_of_family {H : HF} {I : Type} [Fintype I] {T : Set (I → ℂ)}
    {S : Set (Classes H)} (F : (I → ℂ) → Law (radicalDim H))
    (hc : ConstructibleSet T) (hp : ∀ j, PolyOn id (fun t ↦ lawCoordinates (F t) j))
    (hin : ∀ t ∈ T, ∃ a ∈ S, F t ∈ orbit a)
    (hout : ∀ a ∈ S, ∃ t ∈ T, F t ∈ orbit a) :
    Moduli.Constructible S := by
  have he (t : I → ℂ) (a : Classes H) (h : F t ∈ orbit a) :
      tableCode _ (lawCoordinates (F t)) = code a :=
    tableCode_eq (a := a) (encodes_iff_tables.mpr (by rw [tablesOf_eq]; exact ⟨_,h,rfl⟩))
  apply code_constructible_iff.mp
  have h : code '' S = tableCode _ '' ((lawCoordinates ∘ F) '' T) := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨t,ht,ho⟩ := hout a ha
      exact ⟨_,⟨t,ht,rfl⟩,he t a ho⟩
    rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    obtain ⟨a,ha,ho⟩ := hin t ht
    exact ⟨a,ha,(he t a ho).symm⟩
  rw [h]
  exact (tableCode_graph _).image (hc.image hp)

end FiniteHilbert.Segre.Determinants
