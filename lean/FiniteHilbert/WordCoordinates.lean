import FiniteHilbert.ChartConstructible
import FiniteHilbert.ConjugatePresentation
import FiniteHilbert.IdealToForm
import FiniteHilbert.BoundedDescent

/-!
# Normalized word coordinates of one isomorphism class

Every usable choice of standard monomials is a chart of the same
dimension. Its field contains the field of moduli of the algebra.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

variable {H : HF} {a : Classes H} {w : QuotIndex H → Word H}
  {z : ChartIndex H → ℂ} {k : Subfield ℂ}

def wordCoordinates (a : Classes H) (w : QuotIndex H → Word H) :=
  chart H (Space.J '' fiber a) (wordValue H ∘ w)

theorem mem_wordCoordinates :
    z ∈ wordCoordinates a w ↔ ∃ p q, classOf p = a ∧
      Normalized p (wordValue H ∘ w) q ∧ coords q = z := by
  rw [wordCoordinates,Terminal.Paired.chart_range]
  constructor
  · rintro ⟨⟨b,hb⟩,rfl⟩
    exact ⟨_,_,hb,b.norm,rfl⟩
  rintro ⟨p,q,h,hq,rfl⟩
  exact ⟨⟨⟨p,q,hq⟩,h⟩,rfl⟩

theorem exists_words (a : Classes H) : ∃ w, (wordCoordinates a w).Nonempty := by
  obtain ⟨p,hp⟩ := classOf_surjective H a
  obtain ⟨_,w,_,_,h⟩ := word_chart hp
  exact ⟨w,_,mem_wordCoordinates.mpr ⟨_,_,hp,h,rfl⟩⟩

theorem coordinates_form (hz : z ∈ wordCoordinates a w) (hf : Set.range z ⊆ k) :
    Descent.HasForm k a := by
  obtain ⟨p,q,h,hq,rfl⟩ := mem_wordCoordinates.mp hz
  exact form_of_stable h (hq.stable_iff.mpr hf)

theorem coordinates_moduli (k : Subfield ℂ) (hz : z ∈ wordCoordinates a w) :
    Set.range (code a) ⊆ fieldOf k (Set.range z) :=
  (code_mem k a).trans (moduliField_le_of_form (base_le k _)
    (coordinates_form hz (subset_fieldOf k _)))

theorem twist_coordinates (σ : ℂ ≃+* ℂ) (hz : z ∈ wordCoordinates a w) :
    σ ∘ z ∈ wordCoordinates (twistOrder σ H a) w := by
  obtain ⟨p,q,rfl,hq,rfl⟩ := mem_wordCoordinates.mp hz
  apply mem_wordCoordinates.mpr
  have ht := hq.twisted σ
  rw [show truncAut σ H ∘ (wordValue H ∘ w) = wordValue H ∘ w from
    funext fun i ↦ truncAut_word σ (w i)] at ht
  exact ⟨_,_,classOf_twist σ p,ht,funext (twistChart_coords σ q)⟩

theorem stable_coordinates (k : Subfield ℂ) (a : Classes H) (w : QuotIndex H → Word H) :
    Stable k (Set.range (code a)) (wordCoordinates a w) := by
  intro σ hσ z hz
  have he : twistOrder σ H a = a := by
    apply code_injective
    rw [code_twist]
    exact funext fun i ↦ hσ.2 _ (Set.mem_range_self i)
  exact he ▸ twist_coordinates σ hz

theorem add_coordinates (k : Subfield ℂ) (hz : z ∈ wordCoordinates a w) :
    count k a + rankAt k (Set.range (code a)) z = trSize k (Set.range z) := by
  rw [← code_rank,rankAt_add k (Set.finite_range _)]
  exact le_antisymm (trSize_le_of_subset k (Set.finite_range z)
    (Set.union_subset (coordinates_moduli k hz) (subset_fieldOf k _)))
    (trSize_mono k ((Set.finite_range _).union (Set.finite_range z)) Set.subset_union_right)

end FiniteHilbert.Presentation
