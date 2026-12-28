import FiniteHilbert.PresentationSpectrum
import FiniteHilbert.ConjugateBasic

/-!
# Every nonempty open part of a presentation orbit has the full spectrum

We allow the open condition itself to have arbitrary complex coefficients.
The word basis can also be prescribed, provided it works somewhere.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters MvPolynomial
namespace FiniteHilbert.Presentation

variable {H : HF} {a : Classes H} {w : QuotIndex H → Word H}
  {z : ChartIndex H → ℂ} {k : Subfield ℂ}
variable {U : Set (Space H)}

theorem open_coordinate_dimension (p : ChartPoly H)
    (hn : ∃ x ∈ wordCoordinates a w, eval x p ≠ 0) :
    affineDim (wordCoordinates a w) ≤ affineDim {x ∈ wordCoordinates a w | eval x p ≠ 0} := by
  let u := wordValue H ∘ w
  obtain ⟨x,hx,hp⟩ := hn
  obtain ⟨q,f,hq,hf,rfl⟩ := mem_wordCoordinates.mp hx
  have hh : (fiber a ∩ basic u p).Nonempty := ⟨q,hq,(hf.mem_basic p).mpr hp⟩
  have hd := subset_closure_inter_of_isPreirreducible_of_isOpen (fiber_irreducible a).2
    (basic_open _ _) hh
  refine (chart_mono_closure hd u).trans (affineDim_mono ?_)
  rw [Terminal.Paired.chart_range]
  rintro _ ⟨⟨b,hb,ht⟩,rfl⟩
  exact ⟨mem_wordCoordinates.mpr ⟨_,_,hb,b.norm,rfl⟩,(b.norm.mem_basic p).mp ht⟩

theorem open_coordinate_test (hw : (wordCoordinates a w).Nonempty)
    (ho : IsOpen U) (hn : (fiber a ∩ U).Nonempty) :
    ∃ f : ChartPoly H, (∃ x ∈ wordCoordinates a w, eval x f ≠ 0) ∧
      ∀ (p : Space H) (q : QuotMap H), Normalized p (wordValue H ∘ w) q →
        eval (coords q) f ≠ 0 → p ∈ U := by
  let u := wordValue H ∘ w
  obtain ⟨x,hx⟩ := hw
  obtain ⟨p,q,hp,hq,rfl⟩ := mem_wordCoordinates.mp hx
  have hh : (fiber a ∩ basic u 1).Nonempty := ⟨p,hp,(hq.mem_basic 1).mpr (by simp)⟩
  obtain ⟨p',hp',hu',q',hq',_⟩ := (fiber_irreducible a).2 U (basic u 1)
    ho (basic_open _ _) hn hh
  obtain ⟨f,hf,h⟩ := (open_iff_chart U).mp ho u ⟨p',q',hq'⟩ hu'
  exact ⟨f,⟨_,mem_wordCoordinates.mpr ⟨_,_,hp',hq',rfl⟩,hf⟩,
    fun p q hq ↦ h ⟨p,q,hq⟩⟩

theorem local_coordinates (k : Subfield ℂ) (hw : (wordCoordinates a w).Nonempty)
    (ho : IsOpen U) (hn : (fiber a ∩ U).Nonempty) (n : ℕ) :
    (∃ p ∈ fiber a ∩ U, ∃ q, Normalized p (wordValue H ∘ w) q ∧
      trSize k (Set.range (coords q)) = n) ↔
      n ∈ Set.Icc (count k a) (count k a + fiberDimension a) ∧ Available k n := by
  constructor
  · rintro ⟨p,⟨hp,_⟩,q,hq,he⟩
    exact (coordinates_over k hw n).mp ⟨_,mem_wordCoordinates.mpr ⟨_,_,hp,hq,rfl⟩,he⟩
  rintro ⟨⟨hl,hu⟩,ha⟩
  obtain ⟨f,hf,h⟩ := open_coordinate_test hw ho hn
  have hr := (stable_coordinates k a w).open_rank f
    (constructible_fiber a _) (Set.finite_range _) (open_coordinate_dimension f hf)
    (n - count k a)
  have he : affineDim (wordCoordinates a w) = natDim (fiberDimension a) := chart_fiber hw
  rw [he,natDim_le_natDim,code_rank,Nat.add_sub_of_le hl] at hr
  obtain ⟨z,hz,hf',he'⟩ := hr.mp ⟨by omega,ha⟩
  obtain ⟨p,q,hp,hq,rfl⟩ := mem_wordCoordinates.mp hz
  exact ⟨p,⟨hp,h p q hq hf'⟩,q,hq,by rw [← add_coordinates k hz,he',Nat.add_sub_of_le hl]⟩

end FiniteHilbert.Presentation
