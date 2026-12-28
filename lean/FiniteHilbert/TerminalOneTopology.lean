import FiniteHilbert.TerminalStratum

/-!
# The topology in terminal modality one

Every infinite subset is dense. The proper closed sets are exactly
the finite lower sets. Constructible subsets are finite or cofinite.
-/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
variable {S : Set (Classes H)}
include h hp

theorem one_dense (hi : S.Infinite) : Dense S := by
  obtain ⟨j,hj⟩ := Moduli.infinite_stratum hi
  have hc := Moduli.positive_excess hj Set.inter_subset_right
  have hb := hc.trans (lawDim_mono (Moduli.laws_mono Set.inter_subset_right))
  rw [Moduli.laws_stratum] at hb
  have he : r * lastSize H + 1 - embDim H ^ 2 = 1 := by omega
  have hn : 0 < embDim H ^ 2 := pow_pos h.letters_pos _
  rw [← he,h.unique_stratum hp.ge] at hb
  have hl := hc.trans (lawDim_mono (Moduli.laws_mono Set.inter_subset_left))
  rw [dense_iff_closure_eq,← Set.univ_subset_iff,dense_in_iff (Set.subset_univ _)
    h.irreducible_classes]
  apply add_natDim_injective (offset H)
  change familyDimension S + _ = familyDimension (Set.univ : Set (Classes H)) + _
  rw [← family_shift,← family_shift]
  apply le_antisymm (lawDim_mono (Moduli.laws_mono (Set.subset_univ _)))
  rwa [family_shift,h.total_dimension,← natDim_add,
    show r * lastSize H + offset H = j+1 by omega]

theorem one_constructible (hc : Moduli.Constructible S) :
    S.Finite ∨ Sᶜ.Finite := by
  rcases S.finite_or_infinite with hi|hi
  · exact .inl hi
  right
  by_contra hh
  obtain ⟨_,hx,hx'⟩ := hc.meets_dense h.irreducible_classes (Set.subset_univ _)
    (Set.univ_subset_iff.mpr (h.one_dense hp hi).closure_eq)
    (Set.subset_univ Sᶜ) (Set.univ_subset_iff.mpr (h.one_dense hp hh).closure_eq)
  exact hx' hx

theorem one_closed (S : Set (Classes H)) :
    IsClosed S ↔ S = Set.univ ∨ (S.Finite ∧ IsLowerSet S) := by
  refine ⟨fun hc ↦ ?_,?_⟩
  · rcases S.finite_or_infinite with hi|hi
    · exact .inr ⟨hi,(Presentation.closed_iff_lower hi).mp
        ((Moduli.quotient_ideals _).isClosed_preimage.mpr hc)⟩
    exact .inl (hc.closure_eq.symm.trans (h.one_dense hp hi).closure_eq)
  rintro (rfl|⟨hs,hl⟩)
  · exact isClosed_univ
  exact (Moduli.quotient_ideals _).isClosed_preimage.mp
    ((Presentation.closed_iff_lower hs).mpr hl)

end FiniteHilbert.Terminal.Shape
