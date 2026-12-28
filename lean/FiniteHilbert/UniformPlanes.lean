import FiniteHilbert.RationalSlice
import FiniteHilbert.QuotientSlice
import FiniteHilbert.ConstructibleCompact

/-!
# A finite list of rational planes cutting every fibre

The list works even for a family that is not defined over the prime
field. Only the individual planes have to be rational. Constructibility
of the test for a successful cut lets us pass from one plane per fibre
to a finite list.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

abbrev RationalPlane (κ : Type) := κ → Option ↥(⊥ : Subfield ℂ)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {R : Fibers.Relation ι κ}

theorem cut_locus (h : ConstructibleSet (Fibers.graph R)) {C : Set (κ → ℂ)}
    (hc : ConstructibleSet C) :
    ConstructibleSet {x | (R x ∩ C).Nonempty ∧ (R x ∩ C).Finite} := by
  have ht := graph_cut h hc
  convert (Fibers.decomposition _ ht).stratum 0 using 1
  ext x
  exact ⟨fun hx ↦ (finite_fiber_iff ht hx.1).mp hx.2,fun hx ↦
    let hn := Fibers.nonempty_of_dim (show affineDim (R x ∩ C) = natDim 0 from hx).ge
    ⟨hn,(finite_fiber_iff ht hn).mpr hx⟩⟩

theorem finite_planes (h : ConstructibleSet (Fibers.graph R)) :
    ∃ u : Finset (RationalPlane κ), ∀ x, (R x).Nonempty →
      ∃ p ∈ u, (R x ∩ plane p).Nonempty ∧ (R x ∩ plane p).Finite := by
  haveI := prime_countable
  let U (p : RationalPlane κ) :=
    {x | (R x ∩ plane p).Nonempty ∧ (R x ∩ plane p).Finite} ∪
    {x | (R x).Nonempty}ᶜ
  have he : ConstructibleSet {x | (R x).Nonempty} := h.project
  have hu (p : RationalPlane κ) : ConstructibleSet (U p) :=
    (cut_locus h (plane_def p)).union he.compl
  have ha (x) : ∃ p, x ∈ U p := by
    by_cases hn : (R x).Nonempty
    · have hs : ConstructibleSet (R x) :=
        h.preimage (f := Sum.elim x) (by rintro (i|j); exact PolyOn.const _ _; exact PolyOn.coord id _)
      obtain ⟨p,hp⟩ := plane_cut ⊥ hs hn
      exact ⟨p,Or.inl hp⟩
    exact ⟨fun _ ↦ none,Or.inr hn⟩
  obtain ⟨u,hU⟩ := Uniform.finite_cover hu ha
  refine ⟨u,fun x hx ↦ ?_⟩
  obtain ⟨p,hp,hm⟩ := hU x
  exact ⟨p,hp,hm.resolve_right fun h' ↦ h' hx⟩

end FiniteHilbert.Parameters
