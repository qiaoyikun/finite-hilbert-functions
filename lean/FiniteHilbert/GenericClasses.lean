import FiniteHilbert.DenseConjugates

/-!
# Dense conjugacy in an irreducible space of classes

In the equality case the presentation dimension must already be
maximal. The parameter count is then the generic dimension difference.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation
namespace FiniteHilbert.Parameters

variable {H : HF} {d : ℕ} (hi : IsIrreducible (Set.univ : Set (Classes H)))
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d)
    (k : Subfield ℂ) (a : Classes H)

theorem fixed_top : FixedFamily k ∅ (topLevel H) := by
  rw [topLevel_eq]
  exact fixed_stratum k H _

include hi in
theorem irreducible_top : IsIrreducible (topLevel H) :=
  ⟨topLevel_nonempty ⟨hi.1.choose⟩,hi.2.open_subset (topLevel_open _) (Set.subset_univ _)⟩

theorem dense_mem_top (h : Dense (classOrbit k a)) : a ∈ topLevel H := by
  obtain ⟨_,ha,σ,hσ,rfl⟩ := h.inter_open_nonempty _ (topLevel_open H)
    (topLevel_nonempty ⟨a⟩)
  exact (fixed_top k).conjugates_subset ha (classOrbit_eq_iff.mp (hσ.classOrbit_eq a))

include hi hd

theorem dense_count : Dense (classOrbit k a) ↔ count k a + fiberDimension a = d := by
  rw [dense_iff_closure_eq,← Set.univ_subset_iff,dense_in_iff (Set.subset_univ _) hi,
    classOrbit_presentation,hd]
  exact ⟨fun he ↦ le_antisymm (natDim_le_natDim.mp he.le) (natDim_le_natDim.mp he.ge),
    fun he ↦ congrArg natDim he⟩

theorem dense_top : Dense (classOrbit k a) ↔
    a ∈ topLevel H ∧ count k a = d - maxFiber H := by
  have hl := maxFiber_bound ⟨hi.1.choose⟩ hd
  constructor
  · intro ha
    have ht := dense_mem_top k a ha
    have he := (dense_count hi hd k a).mp ha
    rw [show fiberDimension a = maxFiber H from ht] at he
    exact ⟨ht,by omega⟩
  rintro ⟨ha,hc⟩
  exact (dense_count hi hd k a).mpr (by
    rw [hc,show fiberDimension a = maxFiber H from ha,Nat.sub_add_cancel hl])

end FiniteHilbert.Parameters
