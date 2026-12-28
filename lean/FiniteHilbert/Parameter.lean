import FiniteHilbert.ClassTopology

/-!
# The local parameter criterion of Lemma 2.1

The local choice need only be continuous at the proposed limit and
recover the nearby laws up to isomorphism. No continuity is needed
away from this neighbourhood. Regular choices are a special case.
-/

open HilbertModality Filter Topology
namespace FiniteHilbert

variable {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]

/-- A parameter space may give many parameters for the same object.
Pull back the whole set of parameters, including every marking. -/
theorem local_parameter {q : X → Y} (ho : IsOpenMap q) (hc : Continuous q)
    {F : P → Y} (hf : Continuous F) {x : X} {s : X → P}
    (hs : ContinuousAt s x) (he : ∀ᶠ z in 𝓝 x, F (s z) = q z)
    (S : Set Y) :
    q x ∈ closure S ↔ s x ∈ closure (F ⁻¹' S) := by
  constructor
  · intro hx
    have hw : x ∈ closure (q ⁻¹' S) := by
      rw [← ho.preimage_closure_eq_closure_preimage hc]
      exact hx
    rw [mem_closure_iff_frequently] at hw ⊢
    apply hs.tendsto.frequently
    exact (hw.and_eventually he).mono fun z hz ↦ by
      rw [Set.mem_preimage,hz.2]
      exact hz.1
  intro h
  rw [← he.self_of_nhds]
  exact hf.closure_preimage_subset S h

namespace Moduli

variable {H : HF}

/-- The law statement for any union of isomorphism classes. -/
theorem parameter_closure (F : P → LawSpace H) (hf : Continuous F)
    (b : LawSpace H) (s : LawSpace H → P) (hs : ContinuousAt s b)
    (he : ∀ᶠ z in 𝓝 b, (F (s z)).val ∈ lawOrbit z.val)
    (S : Set (Classes H)) :
    b.val ∈ lawClosure (Presentation.laws S) ↔
      s b ∈ closure {p | (F p).classOf ∈ S} := by
  rw [← mem_closure]
  apply local_parameter (open_laws H) (quotient_laws H).continuous
    ((quotient_laws H).continuous.comp hf) hs
  exact he.mono fun z hz ↦ ((ofLaw_eq_iff z.locus (F (s z)).locus).mpr hz).symm

/-- Lemma 2.1 for an individual pair of radical laws. -/
theorem parameter_criterion (F : P → LawSpace H) (hf : Continuous F)
    (a b : LawSpace H) (s : LawSpace H → P) (hs : ContinuousAt s b)
    (he : ∀ᶠ z in 𝓝 b, (F (s z)).val ∈ lawOrbit z.val) :
    Degenerates a.val b.val ↔
      ∃ p, (F p).val ∈ lawOrbit b.val ∧ p ∈ closure {t | (F t).val ∈ lawOrbit a.val} := by
  have h : ∀ (x : LawSpace H) (t : P), (F t).val ∈ lawOrbit x.val ↔
      (F t).classOf = x.classOf :=
    fun x t ↦ ((ofLaw_eq_iff x.locus (F t).locus).symm.trans eq_comm)
  simp only [h]
  erw [← ofLaw_le_iff a.locus b.locus]
  change b.classOf ≤ a.classOf ↔ _
  rw [← specializes_iff,specializes_iff_mem_closure]
  have hc := (quotient_laws H).continuous.comp hf
  constructor
  · intro hb
    refine ⟨s b,(h b _).mp he.self_of_nhds,?_⟩
    exact (local_parameter (open_laws H) (quotient_laws H).continuous hc hs
      (he.mono fun z hz ↦ (h z _).mp hz) {a.classOf}).mp hb
  rintro ⟨p,hp,hc'⟩
  rw [← hp]
  exact hc.closure_preimage_subset {a.classOf} hc'

end Moduli
end FiniteHilbert
