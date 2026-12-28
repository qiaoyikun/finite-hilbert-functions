import FiniteHilbert.FibreInterpolation

/-!
# The field of a point in a finite fibre

A separating linear form is primitive for every point whose
conjugates stay inside the set. The same form works for all the
points and for all admissible base fields.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Codes

variable {ι κ : Type} [Fintype κ] {L : Subfield ℂ} {S : Set (κ → ℂ)}
  {x : κ → ℂ} {a : ℕ}

theorem adjoin_linear_eq (hi : Set.InjOn (linear a) S) (hx : x ∈ S)
    (hs : conjugates L x ⊆ S) :
    IntermediateField.adjoin L {linear a x} = IntermediateField.adjoin L (Set.range x) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff,Set.singleton_subset_iff]
    apply mem_generated_iff.mpr
    intro σ hσ
    have he : σ ∘ x = x := funext fun j ↦ hσ.2 _ (Set.mem_range_self j)
    exact (linear_map a σ x).symm.trans (congrArg (linear a) he)
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨j,rfl⟩
  apply mem_generated_iff.mpr
  intro σ hσ
  have hm := hs (show σ ∘ x ∈ conjugates L x from ⟨σ,hσ.mono (Set.empty_subset _),rfl⟩)
  exact congrFun (hi hm hx ((linear_map a σ x).trans (hσ.2 _ (Set.mem_singleton _)))) j

omit [Fintype κ] in
theorem fibre_conjugates {k : Subfield ℂ} {R : Fibers.Relation ι κ} {u : ι → ℂ}
    (hs : Stable k ∅ (Fibers.graph R)) (hx : x ∈ R u) :
    conjugates (IntermediateField.adjoin k (Set.range u)).toSubfield x ⊆ R u := by
  rintro _ ⟨σ,hσ,rfl⟩
  have hf := fixes_adjoin_iff.mp hσ
  have he : σ ∘ u = u := funext fun j ↦ hf.2 _ (Set.mem_range_self j)
  have ht := conjugate_mem hs (hf.mono (Set.empty_subset _)) u x hx
  rwa [he] at ht

theorem adjoin_root_eq {t : ℂ} (h : S.Finite) (ht : (equation h).eval t = 0)
    (hs : conjugates L (recover h t) ⊆ S) :
    IntermediateField.adjoin L {t} = IntermediateField.adjoin L (Set.range (recover h t)) := by
  obtain ⟨hx,he⟩ := recover_root h ht
  exact (congrArg (fun z ↦ IntermediateField.adjoin L {z}) he.symm).trans
    (adjoin_linear_eq (first_injective h) hx hs)

end FiniteHilbert.Codes
