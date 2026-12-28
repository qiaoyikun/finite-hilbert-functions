import FiniteHilbert.ConstructibleClasses
import FiniteHilbert.ClassTopology

/-! Constructibility of locally closed sets in the unmarked quotient. -/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Moduli

variable {H : HF} {S T : Set (Classes H)}

theorem laws_mono (h : S ⊆ T) : Presentation.laws S ⊆ Presentation.laws T := by
  intro b hb
  obtain ⟨a,ha,he⟩ := Set.mem_iUnion₂.mp hb
  exact orbit_in_laws (h ha) he

theorem Constructible.diff (hs : Constructible S) (ht : Constructible T) :
    Constructible (S \ T) := by
  have he : Presentation.laws (S \ T) = Presentation.laws S \ Presentation.laws T := by
    ext b
    by_cases h : b ∈ X H
    · let c : Locus H := ⟨b,h⟩
      exact (Presentation.mem_laws _ c).trans (and_congr
        (Presentation.mem_laws S c).symm (not_congr (Presentation.mem_laws T c).symm))
    exact iff_of_false (fun hb ↦ h (Presentation.laws_subset _ hb))
      (fun hb ↦ h (Presentation.laws_subset _ hb.1))
  rw [Constructible,he,Set.image_diff lawCoordinates_injective]
  exact ConstructibleSet.diff hs ht

theorem constructible_closed (h : IsClosed S) : Constructible S := by
  have he : lawCoordinates '' Presentation.laws S =
      (lawCoordinates '' X H) ∩ zeroLocus (equations (Presentation.laws S)) := by
    ext x
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨⟨_,Presentation.laws_subset _ hb,rfl⟩,subset_lawClosure _ hb⟩
    rintro ⟨⟨b,hb,rfl⟩,hu⟩
    let c : LawSpace H := ⟨b,hb⟩
    have hc : c.classOf ∈ closure S := (mem_closure S c).mpr hu
    exact ⟨b,(Presentation.mem_laws _ c.locus).mpr (h.closure_eq ▸ hc),rfl⟩
  rw [Constructible,he]
  exact (constructible_X H).inter (algebraic_zeroLocus _).constructible

theorem constructible_locallyClosed (h : IsLocallyClosed S) : Constructible S := by
  obtain ⟨U,V,ho,hc,rfl⟩ := h
  rw [Set.inter_comm,← compl_compl U,← Set.diff_eq]
  exact (constructible_closed hc).diff (constructible_closed ho.isClosed_compl)

end FiniteHilbert.Moduli
