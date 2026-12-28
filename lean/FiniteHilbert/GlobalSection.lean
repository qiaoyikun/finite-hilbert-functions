import FiniteHilbert.UniformPlanes
import FiniteHilbert.MinimalSection
import FiniteHilbert.AffineSizes

/-!
# A simultaneous finite section for all equivalence classes

Take every point on a listed plane if its class meets that plane
finitely, and discard that intersection otherwise. The output is a set
of points, so coincidences on different planes are counted only once.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι : Type} {k : Subfield ℂ} {R : Fibers.Relation ι ι}

def selected (R : Fibers.Relation ι ι) (u : Finset (RationalPlane ι)) :=
  ⋃ p : u, sectionSet R Set.univ (plane p.val)

theorem mem_selected (h : Invariant k R) (u : Finset (RationalPlane ι))
    {x y : ι → ℂ} (hy : y ∈ R x) :
    y ∈ selected R u ↔ ∃ p ∈ u, y ∈ plane p ∧ (R x ∩ plane p).Finite := by
  rw [selected,Set.mem_iUnion]
  constructor
  · rintro ⟨p,_,hp,hf⟩
    rw [h.same _ _ hy] at hf
    exact ⟨_,p.property,hp,hf⟩
  rintro ⟨p,hp,he,hf⟩
  exact ⟨⟨p,hp⟩,trivial,he,by change (R y ∩ plane p).Finite; rwa [h.same _ _ hy]⟩

theorem selected_finite (h : Invariant k R) (u : Finset (RationalPlane ι)) (x : ι → ℂ) :
    (R x ∩ selected R u).Finite := by
  rw [selected,Set.inter_iUnion]
  exact Set.finite_iUnion fun p ↦ section_finite h _ _ x

variable [Fintype ι]

theorem selected_section (h : Invariant k R) (u : Finset (RationalPlane ι)) :
    Section k R Set.univ (selected R u) := by
  refine ⟨Set.subset_univ _,constructible_iUnion (fun p : u ↦
    h.section_def constructible_univ (plane_def p.val)),?_,selected_finite h u⟩
  intro σ hσ x hx
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨p,h.section_stable (S := Set.univ) (fun _ _ _ _ ↦ trivial)
    (plane_stable bot_le p.val) σ hσ x hp⟩

/-- A rational section and a uniform fibre bound. -/
structure Multisection (R : Fibers.Relation ι ι) where
  planes : Finset (RationalPlane ι)
  bound : ℕ
  hits : ∀ x, (R x ∩ selected R planes).Nonempty
  size : ∀ x, (R x ∩ selected R planes).ncard ≤ bound

theorem Invariant.multisection (h : Invariant k R) : Nonempty (Multisection R) := by
  obtain ⟨u,hu⟩ := finite_planes h.graph
  obtain ⟨B,hB⟩ := Uniform.finite_bound (graph_cut h.graph (selected_section h u).constructible)
    (selected_finite h u)
  refine ⟨u,B,fun x ↦ ?_,hB⟩
  obtain ⟨p,hp,⟨y,hy,hy'⟩,hf⟩ := hu x ⟨x,h.refl x⟩
  exact ⟨y,hy,(mem_selected h u hy).mpr ⟨p,hp,hy',hf⟩⟩

end FiniteHilbert.Parameters
