import FiniteHilbert.MinimalPresentations
import FiniteHilbert.ManyConjugates

/-!
# Multiplicity at every rank strictly above the minimum
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters Cardinal MvPolynomial
namespace FiniteHilbert.Presentation

variable {H : HF} {a : Classes H} {n : ℕ} {k : Subfield ℂ} {U : Set (Space H)}

theorem word_rank_stable (k : Subfield ℂ) (a : Classes H) (w : QuotIndex H → Word H) (n : ℕ) :
    Stable k (Set.range (code a)) {z ∈ wordCoordinates a w | trSize k (Set.range z) = n} := by
  rintro σ hσ x ⟨hx,he⟩
  exact ⟨stable_coordinates k a w _ hσ _ hx,by rw [Set.range_comp,hσ.trSize_image,he]⟩

theorem many_at_rank (ho : IsOpen U) (hn : (fiber a ∩ U).Nonempty) (hc : count k a < n)
    (hu : n ≤ count k a + fiberDimension a) (ha : Available k n) :
    Nonempty (↥{p ∈ fiber a ∩ U | idealRank k p = n} ≃ ℂ) := by
  obtain ⟨p,⟨hp,hp'⟩,he⟩ := (local_ranks k ho hn n).mpr ⟨⟨hc.le,hu⟩,ha⟩
  obtain ⟨w,hf⟩ := (has_word_map p).choose_spec
  let u := wordValue H ∘ w
  let x := coords (wordMap p)
  have hx : x ∈ wordCoordinates a w := mem_wordCoordinates.mpr ⟨_,_,hp,hf,rfl⟩
  obtain ⟨f,hp₁,hp₂⟩ := (open_iff_chart U).mp ho u ⟨p,wordMap p,hf⟩ hp'
  have hi : ¬ Set.range x ⊆ fieldOf k (Set.range (code a)) := fun ht ↦
    hc.ne (((minimal_iff k hp).mpr (stable_coordinates_iff.mpr ht)).symm.trans he)
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := Set.not_subset.mp hi
  let T := {z ∈ wordCoordinates a w | trSize k (Set.range z) = n}
  let Y := {z ∈ T | eval z f ≠ 0}
  have hy : #ℂ ≤ #Y :=
    (word_rank_stable k a w n).local_many (x := x) ⟨hx,he⟩ hp₁ hi
  choose J q hJ hq hz using fun y : Y ↦ mem_wordCoordinates.mp y.property.1.1
  let S := {b ∈ fiber a ∩ U | idealRank k b = n}
  let g (y : Y) : S := ⟨J y,⟨hJ y,hp₂ ⟨J y,q y,hq y⟩ (by
    change eval (coords (q y)) f ≠ 0
    rw [hz]; exact y.property.2)⟩,by
      rw [(hq y).ideal_rank,hz]; exact y.property.1.2⟩
  have hg : Function.Injective g := by
    intro y z h
    have h' : J y = J z := congrArg Subtype.val h
    have heq := (hq y).unique (show Normalized (J y) u (q z) by rw [h']; exact hq z)
    exact Subtype.ext ((hz y).symm.trans ((congrArg coords heq).trans (hz z)))
  apply Cardinal.eq.mp
  refine le_antisymm ?_ (hy.trans (mk_le_of_injective hg))
  have h : #S ≤ #(⊤ : Subfield ℂ) :=
    stable_card_le fun _ _ ↦ stable_coordinates_iff.mpr fun _ _ ↦ Subfield.mem_top _
  exact h.trans (mk_set_le _)

end FiniteHilbert.Presentation
