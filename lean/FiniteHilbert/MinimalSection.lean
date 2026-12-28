import FiniteHilbert.QuotientSlice
import FiniteHilbert.RationalSlice
import FiniteHilbert.PointSpectrum

/-!
# Representatives of least transcendence degree

If a stable section meets an orbit finitely, every point of the
intersection is algebraic over any parameters defining the orbit.
In particular every such representative has minimum coordinate rank.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι : Type} {k : Subfield ℂ} {R : Fibers.Relation ι ι}
  {S T C : Set (ι → ℂ)} {x y : ι → ℂ} {B : Set ℂ}

theorem Invariant.over_point (h : Invariant k R) (x : ι → ℂ) :
    Stable k (Set.range x) (R x) := by
  intro σ hσ y hy
  have he : σ ∘ x = x := funext fun i ↦ hσ.2 _ (Set.mem_range_self i)
  have hi := h.conjugate σ (hσ.mono (Set.empty_subset _)) x y hy
  rwa [he] at hi

/-- All entries of x are algebraic over any parameters defining S, if
a cut defined over the base field singles out finitely many points of S. -/
theorem coordinates_algebraic (hs : Stable k B S)
    (ht : Stable k ∅ T) (hf : (S ∩ T).Finite) (hx : x ∈ S ∩ T) :
    Set.range x ⊆ fieldOf k B := by
  rintro _ ⟨i,rfl⟩
  apply algebraic_of_finite (hf.image (fun y ↦ y i))
  intro σ hσ
  exact ⟨σ ∘ x,⟨hs _ hσ x hx.1,ht _ (hσ.mono (Set.empty_subset _)) x hx.2⟩,rfl⟩

/-- A single finite rational cut gives an algebraic witness, even when
the base and the parameter set are uncountable. -/
theorem Stable.algebraic_point [Fintype ι] (h : Stable k B S) (hs : ConstructibleSet S)
    (hn : S.Nonempty) : ∃ x ∈ S, Set.range x ⊆ fieldOf k B := by
  obtain ⟨T,_,ht,⟨x,hx⟩,hf⟩ := finite_cut k hs hn
  exact ⟨x,hx.1,coordinates_algebraic h ht hf hx⟩

/-- A section over the base field meeting every class finitely often.
It may omit entire classes. -/
structure Section (k : Subfield ℂ) (R : Fibers.Relation ι ι)
    (S T : Set (ι → ℂ)) : Prop where
  subset : T ⊆ S
  constructible : ConstructibleSet T
  stable : Stable k ∅ T
  finite : ∀ x, (R x ∩ T).Finite

variable [Fintype ι]

theorem Invariant.through (h : Invariant k R) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) (hx : R x ⊆ S) :
    ∃ T, Section k R S T ∧ (R x ∩ T).Nonempty := by
  obtain ⟨C,hc,hb,⟨y,hy,hyc⟩,hf⟩ := finite_cut k (h.fiber x) ⟨x,h.refl x⟩
  refine ⟨sectionSet R S C,⟨fun _ hz ↦ hz.1,h.section_def hs hc,
    h.section_stable ha hb,section_finite h S C⟩,y,hy,hx hy,hyc,?_⟩
  rwa [h.same _ _ hy]

theorem Section.bound (ht : Section k R S T) (h : Invariant k R)
    {j n : ℕ} (hcl : ∀ y ∈ S, R y ⊆ S)
    (hd : ∀ y ∈ S, affineDim (R y) = natDim j) (hn : natDim n ≤ affineDim T) :
    natDim (j + n) ≤ affineDim S := by
  apply Fibers.parameter_bound (k := 0) h.graph ht.constructible hn
    (fun y hy ↦ hcl y (ht.subset hy)) (fun y hy ↦ hd y (ht.subset hy))
  intro y _
  exact affineDim_le_zero_of_finite ((ht.finite y).subset fun _ hz ↦ ⟨h.symmetric hz.2,hz.1⟩)

theorem Section.minimal (ht : Section k R S T) (h : Invariant k R)
    (hx : x ∈ T) (hy : y ∈ R x) :
    trSize k (Set.range x) ≤ trSize k (Set.range y) :=
  trSize_le_of_subset k (Set.finite_range _)
    (coordinates_algebraic (h.over_point y) ht.stable (ht.finite y)
      ⟨h.symmetric hy,hx⟩)

theorem Invariant.rank_bound (h : Invariant k R) {j : ℕ}
    (hd : affineDim (R x) = natDim j) (hy : y ∈ R x) :
    trSize k (Set.range y) ≤ trSize k (Set.range x) + j := by
  have he := ((h.over_point x).truncated (Set.finite_range x) (h.fiber x)).upper hy
  rw [hd,natDim_le_natDim] at he
  apply (trSize_mono k ((Set.finite_range x).union (Set.finite_range y))
    Set.subset_union_right).trans
  rw [← rankAt_add k (Set.finite_range x) y]
  exact Nat.add_le_add_left he _

variable {j : ℕ}

theorem Section.point_bound (ht : Section k R S T) (h : Invariant k R)
    (hcl : ∀ y ∈ S, R y ⊆ S) (hd : ∀ y ∈ S, affineDim (R y) = natDim j)
    (hx : x ∈ T) : natDim (j + trSize k (Set.range x)) ≤ affineDim S :=
  ht.bound h hcl hd (ht.stable.point_bound ht.constructible hx)

/-- A section attaining any prescribed admissible rank, without
selecting normal forms or assuming that there is a geometric quotient. -/
theorem Invariant.quotient_spectrum [Countable k] (h : Invariant k R) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) (hcl : ∀ y ∈ S, R y ⊆ S)
    (hd : ∀ y ∈ S, affineDim (R y) = natDim j) (r : ℕ) :
    natDim (j + r) ≤ affineDim S ↔
      ∃ T, Section k R S T ∧ ∃ x ∈ T, trSize k (Set.range x) = r := by
  constructor
  · intro hr
    obtain ⟨x,hx,he⟩ := (ha.dimension hs _).mp hr
    obtain ⟨T,ht,y,hy,hyt⟩ := h.through hs ha (hcl x hx)
    have hle := h.rank_bound (hd _ (ht.subset hyt)) (h.symmetric hy)
    rw [he] at hle
    have hy' := ht.stable.point_bound ht.constructible hyt
    exact ⟨T,ht,(ht.stable.dimension ht.constructible r).mp
      ((natDim_le_natDim.mpr (by omega)).trans hy')⟩
  rintro ⟨T,ht,x,hx,rfl⟩
  exact ht.point_bound h hcl hd hx

theorem Invariant.least_rank (h : Invariant k R) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) (hcl : ∀ y ∈ S, R y ⊆ S)
    (hd : ∀ y ∈ S, affineDim (R y) = natDim j) (hx : x ∈ S) :
    ∃ y ∈ R x, natDim (j + trSize k (Set.range y)) ≤ affineDim S ∧
      ∀ z ∈ R x, trSize k (Set.range y) ≤ trSize k (Set.range z) := by
  obtain ⟨T,ht,y,hy,hyt⟩ := h.through hs ha (hcl x hx)
  refine ⟨_,hy,ht.point_bound h hcl hd hyt,fun z hz ↦ ht.minimal h hyt ?_⟩
  rwa [h.same _ _ hy]

end FiniteHilbert.Parameters
