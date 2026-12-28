import FiniteHilbert.ProjectionDirection
import FiniteHilbert.RationalRows
import HilbertModality.ExtraOrbit

/-!
# A rational linear projection with finite fibres

For a constructible set of dimension at most m, rational rows suffice
to obtain a map to m-space with all fibres finite. The hypothesis uses
a dimension threshold so that the empty set is included as well.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Projection

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : Set (ι → ℂ)} {m : ℕ}

/-- A proper dimension bound gives a nonzero vanishing polynomial. -/
theorem nonzero_equation (h : ¬natDim (Fintype.card ι) ≤ affineDim S) :
    ∃ p : MvPolynomial ι ℂ, p ≠ 0 ∧ p ∈ vanishingIdeal S := by
  by_contra! hn
  have he : vanishingIdeal S = vanishingIdeal (Set.univ : Set (ι → ℂ)) := by
    ext p
    constructor
    · intro hp
      by_cases hne : p = 0
      · rw [hne]
        exact Ideal.zero_mem _
      exact (hn p hne hp).elim
    exact fun hp ↦ mem_vanishingIdeal_iff.mpr (fun x _ ↦ mem_vanishingIdeal_iff.mp hp x trivial)
  have hd : affineDim S = affineDim (Set.univ : Set (ι → ℂ)) := by
    rw [affineDim,he,affineDim]
  exact h (hd.trans Extra.univ_dim).ge

theorem one_projection {T : Set (Option ι → ℂ)}
    (hd : ¬natDim (Fintype.card ι + 1) ≤ affineDim T) :
    ∃ P : ι → Option ι → ℚ, FiniteFibres (values P) T := by
  obtain ⟨p,hp,he⟩ := nonzero_equation (S := T) (by rwa [Fintype.card_option])
  obtain ⟨v,hv,h⟩ := finite_direction hp
  refine ⟨along v,finite_along (hv none) (fun x ↦ (h x).subset ?_)⟩
  intro t ht
  exact mem_vanishingIdeal_iff.mp he _ ht

private def CanProject (m : ℕ) (ι : Type) [Fintype ι] : Prop :=
  ∀ S : Set (ι → ℂ), ConstructibleSet S → (¬natDim (m+1) ≤ affineDim S) →
    ∃ P : Fin m → ι → ℚ, FiniteFibres (values P) S

private theorem pad_enough (hm : Fintype.card ι ≤ m) : CanProject m ι := by
  intro S _ _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin m) by rwa [Fintype.card_fin])
  exact ⟨pad e,finiteFibres_injective (values_pad_injective e) S⟩

private theorem project_after (h : CanProject m κ) (hs : ConstructibleSet S)
    (hd : ¬natDim (m+1) ≤ affineDim S)
    (P : κ → ι → ℚ) (hf : FiniteFibres (values P) S) :
    ∃ Q : Fin m → ι → ℚ, FiniteFibres (values Q) S := by
  obtain ⟨Q,hQ⟩ := h _ (values_image P hs) fun he ↦ hd (he.trans (dim_values P S))
  exact ⟨_,(values_comp Q P).symm ▸ hQ.comp hf⟩

private theorem induction (m : ℕ) (ι : Type) [Fintype ι] : CanProject m ι := by
  refine Fintype.induction_empty_option (P := fun α _ ↦ CanProject m α)
    ?_ (pad_enough (by simp)) ?_ ι
  · intro α β _ e ih
    letI := Fintype.ofEquiv β e.symm
    intro S hs hd
    exact project_after ih hs hd (pad e.symm.toEmbedding)
      (finiteFibres_injective (values_pad_injective _) _)
  intro α _ ih
  by_cases hm : Fintype.card (Option α) ≤ m
  · exact pad_enough hm
  rw [Fintype.card_option] at hm
  intro S hs hd
  obtain ⟨P,hP⟩ := one_projection (T := S) (fun he ↦ hd
    ((natDim_le_natDim.mpr (show m+1 ≤ Fintype.card α + 1 by omega)).trans he))
  exact project_after ih hs hd P hP

theorem finite_projection (hs : ConstructibleSet S) (hd : ¬natDim (m+1) ≤ affineDim S) :
    ∃ P : Fin m → ι → ℚ, FiniteFibres (values P) S :=
  induction m ι S hs hd

end FiniteHilbert.Projection
