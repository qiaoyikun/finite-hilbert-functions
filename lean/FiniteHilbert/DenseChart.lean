import FiniteHilbert.TerminalDimension
import FiniteHilbert.PolynomialQuotients
import FiniteHilbert.TupleOrbitDimension

/-!
# Measuring an irreducible family in one quotient chart

All marks are allowed. A chart meeting an irreducible family measures
its full dimension, even for a nonconstructible family.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters MvPolynomial
namespace FiniteHilbert.Presentation

variable {H : HF} {u v : Marks H} {S : Set (Space H)}

theorem chart_mono_closure {T : Set (Space H)} (h : S ⊆ closure T) (u : Marks H) :
    affineDim (chart H (Space.J '' S) u) ≤ affineDim (chart H (Space.J '' T) u) := by
  rw [← closure_dimension (chart H (Space.J '' T) u), Terminal.Paired.chart_range,
    Terminal.Paired.chart_range]
  apply affineDim_mono
  rintro _ ⟨⟨b,hb⟩,rfl⟩
  refine mem_zeroLocus_iff.mpr fun f hf ↦ (closure_iff_chart T b).mp (h hb) f ?_
  intro a ha
  exact mem_vanishingIdeal_iff.mp hf _ ⟨⟨a,ha⟩,rfl⟩

theorem compare_marks (hu : ∀ p ∈ S, p ∈ basic u 1) (v : Marks H) :
    affineDim (chart H (Space.J '' S) v) ≤ affineDim (chart H (Space.J '' S) u) := by
  rw [Terminal.Paired.chart_range,Terminal.Paired.chart_range]
  let A := {b : Entry v // b.point ∈ S}
  rcases isEmpty_or_nonempty A with he|ha
  · rw [Set.range_eq_empty,affineDim_empty]
    exact bot_le
  obtain ⟨a⟩ := ha
  choose q hq _ using fun b : A ↦ hu b.val.point b.property
  let g (b : A) : Entry u := ⟨b.val.point,q b,hq b⟩
  obtain ⟨f,hf,hp⟩ := chart_section (g a)
  let x (b : A) := chartCoords (g b)
  have hl (i) : PolyOn x (fun b ↦ input (f (g b)) i) := by
    obtain ⟨p,h⟩ := hp i
    exact ⟨p, fun b ↦ h (g b)⟩
  refine (chart_parameters (fun b : A ↦ b.val) (fun b ↦ (f (g b)).L)
    (fun b ↦ (hf (g b)).kernel) (poly_bottom (f ∘ g) hl)).trans (affineDim_mono ?_)
  rintro _ ⟨b,rfl⟩
  exact ⟨⟨g b,b.property⟩,rfl⟩

theorem chart_full (hi : IsPreirreducible S) (hu : (chart H (Space.J '' S) u).Nonempty) :
    affineDim (chart H (Space.J '' S) u) = idealDim H (Space.J '' S) := by
  refine le_antisymm (le_iSup (fun v ↦ affineDim (chart H (Space.J '' S) v)) u) ?_
  rw [Terminal.Paired.chart_range] at hu
  obtain ⟨_,⟨b,hb⟩,rfl⟩ := hu
  have hm := subset_closure_inter_of_isPreirreducible_of_isOpen hi (basic_open u 1)
    ⟨b.point,hb,(b.norm.mem_basic 1).mpr (by simp)⟩
  refine iSup_le fun v ↦ (chart_mono_closure hm v).trans ?_
  exact (compare_marks (S := S ∩ basic u 1) (fun _ hp ↦ hp.2) v).trans
    (chart_mono_closure (Set.inter_subset_left.trans subset_closure) _)

theorem chart_fiber {a : Classes H} (hu : (chart H (Space.J '' fiber a) u).Nonempty) :
    affineDim (chart H (Space.J '' fiber a) u) = natDim (fiberDimension a) :=
  (chart_full (fiber_irreducible a).2 hu).trans (fiberDimension_spec a)

end FiniteHilbert.Presentation
