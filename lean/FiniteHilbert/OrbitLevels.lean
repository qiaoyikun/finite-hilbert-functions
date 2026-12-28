import FiniteHilbert.OrbitLines
import FiniteHilbert.PointOrbitBound

/-!
# Number of conjugacy orbits at each parameter count

In the top rank only finitely many orbits occur. Every attainable
rank strictly below the dimension gives exactly as many orbits as
there are elements of the base field.
-/

noncomputable section
open HilbertModality Cardinal
namespace FiniteHilbert.Parameters

variable {ι κ : Type} {k : Subfield ℂ}

private def OrbitCounts (k : Subfield ℂ) (ι : Type) : Prop :=
  ∀ S : Set (ι → ℂ), ConstructibleSet S → Stable k ∅ S → TopFinite k S ∧ LowerFull k S

private theorem orbit_relabel [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ih : OrbitCounts k ι) : OrbitCounts k κ := by
  intro S hs ha
  let T := (fun x : ι → ℂ ↦ x ∘ e.symm) ⁻¹' S
  have ht : ConstructibleSet T := hs.preimage
    (f := fun x : ι → ℂ ↦ x ∘ e.symm) (fun i ↦ PolyOn.coord id (e.symm i))
  have hb : Stable k ∅ T := fun σ hσ x hx ↦ ha σ hσ (x ∘ e.symm) hx
  have he : (fun x : ι → ℂ ↦ x ∘ e.symm) '' T = S := by
    apply Set.image_preimage_eq
    exact fun x ↦ ⟨x ∘ e,by funext i; simp⟩
  have hd := affineDim_relabel e.symm T
  rw [he] at hd
  obtain ⟨hu,hl⟩ := ih T ht hb
  constructor
  · intro r hn
    rw [hd] at hn
    refine ((hu r hn).image (fun o ↦ (fun z ↦ z ∘ e.symm) '' o)).subset ?_
    rintro _ ⟨x,⟨hx,hr⟩,rfl⟩
    have hx' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    refine ⟨_,⟨x ∘ e,⟨show (x ∘ e) ∘ e.symm ∈ S by rwa [hx'],
      by rw [e.surjective.range_comp,hr]⟩,rfl⟩,?_⟩
    change (fun z ↦ z ∘ e.symm) '' conjugates k _ = _
    rw [← conjugates_comp,hx']
  intro r hr hav
  rw [hd] at hr
  obtain ⟨i,hi⟩ := hl _ hr hav
  refine ⟨e i,hi.subset (Set.diff_subset_diff_right ?_)⟩
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
  exact ⟨x ∘ e.symm,⟨hx,by rw [e.symm.surjective.range_comp,hx']⟩,by simp⟩

private theorem orbit_step [Fintype ι] (ih : OrbitCounts k ι) : OrbitCounts k (ι ⊕ Unit) := by
  intro S hs ha
  obtain ⟨h₁,h₂⟩ := ih _ hs.lineFinite ha.finiteBase
  obtain ⟨h₃,h₄⟩ := ih _ hs.lineInfinite ha.largeBase
  have hu : above S (finiteBase S) ∪ above S (largeBase S) = S := by
    apply Set.Subset.antisymm
    · exact fun _ h ↦ h.elim And.left And.left
    intro w hw
    rcases (lineFiber S (w ∘ Sum.inl)).finite_or_infinite with h|h
    · left
      refine ⟨hw,⟨w (.inr ()),?_⟩,h⟩
      change Line.join _ _ ∈ S
      rwa [Line.join_proj]
    exact Or.inr ⟨hw,h⟩
  exact ⟨hu ▸ (h₁.lineFinite hs ha).union (h₃.lineInfinite hs ha),
    hu ▸ (h₂.lineFinite hs ha).union (h₄.lineInfinite hs ha)⟩

private theorem orbit_counts (k : Subfield ℂ) (ι : Type) [Fintype ι] : OrbitCounts k ι := by
  refine Fintype.induction_empty_option (P := fun α _ ↦ OrbitCounts k α) ?_ ?_ ?_ ι
  · intro α β _ e ih
    letI := Fintype.ofEquiv β e.symm
    exact orbit_relabel e ih
  · intro S _ _
    refine ⟨fun _ _ ↦ (Set.toFinite _).image _,?_⟩
    intro r hd
    have h := natDim_le_natDim.mp (hd.trans (affineDim_le_zero_of_finite (Set.toFinite _)))
    omega
  intro α _ ih
  let e : α ⊕ Unit ≃ Option α :=
    ⟨Sum.elim some (fun _ ↦ none),fun a ↦ Option.elim a (.inr ()) Sum.inl,
      by rintro (a|⟨⟩) <;> rfl,by rintro (_|_) <;> rfl⟩
  exact orbit_relabel e (orbit_step ih)

variable [Fintype ι] {S : Set (ι → ℂ)} {r : ℕ}

theorem Stable.topFinite (ha : Stable k ∅ S) (hs : ConstructibleSet S) :
    TopFinite k S := (orbit_counts k ι S hs ha).1

theorem Stable.lowerFull (ha : Stable k ∅ S) (hs : ConstructibleSet S) :
    LowerFull k S := (orbit_counts k ι S hs ha).2


theorem Stable.orbits_nonempty (ha : Stable k ∅ S) (hs : ConstructibleSet S) (r : ℕ) :
    (pointOrbits k S r).Nonempty ↔ natDim r ≤ affineDim S ∧ Available k r :=
  pointOrbits_nonempty.trans (ha.dimension_iff hs r).symm

/-- Below the dimension the exact cardinality is that of k, whenever
there is enough transcendence degree in the ambient extension. -/
theorem Stable.orbits_card (ha : Stable k ∅ S) (hs : ConstructibleSet S)
    (hd : natDim (r+1) ≤ affineDim S) (hav : Available k r) :
    #↥(pointOrbits k S r) = #k := by
  obtain ⟨i,ht⟩ := ha.lowerFull hs _ hd hav
  let T := (k : Set ℂ) \ (fun x ↦ x i) '' rankLevel k S r
  let U := (k : Set ℂ) \ T
  have hi : (k : Set ℂ).Infinite := Set.infinite_coe_iff.mp inferInstance
  letI : Infinite U := Set.infinite_coe_iff.mpr (hi.diff ht)
  have he (u : U) : ∃ x ∈ rankLevel k S r, x i = u.val :=
    of_not_not fun hn ↦ u.property.2 ⟨u.property.1,hn⟩
  choose f hf fe using he
  let g : U → pointOrbits k S r := fun u ↦ ⟨_,f u,hf u,rfl⟩
  have hg : Function.Injective g := by
    intro u v h
    have he' : conjugates k (f u) = conjugates k (f v) := congrArg Subtype.val h
    obtain ⟨σ,hσ,heq⟩ := conjugates_eq_iff.mp he'
    have he'' := congrFun heq i
    rw [Function.comp_apply,fe,fe,hσ.1 _ u.property.1] at he''
    exact Subtype.ext he''
  have hu := aleph0_le_mk U
  refine le_antisymm (pointOrbits_le _ _ _) (le_trans ?_ (mk_le_of_injective hg))
  exact (le_mk_diff_add_mk (k : Set ℂ) T).trans_eq
    (add_eq_left hu (ht.countable.le_aleph0.trans hu))

theorem Stable.orbits_finite_iff (ha : Stable k ∅ S) (hs : ConstructibleSet S)
    (hav : Available k r) :
    (pointOrbits k S r).Finite ↔ ¬natDim (r+1) ≤ affineDim S := by
  refine ⟨fun hf hd ↦ ?_,ha.topFinite hs _⟩
  obtain ⟨e⟩ := Cardinal.eq.mp (ha.orbits_card hs hd hav)
  letI := hf.to_subtype
  exact (Set.infinite_univ : (Set.univ : Set k).Infinite)
    (by letI := Finite.of_equiv _ e; exact Set.toFinite _)

theorem Stable.orbits_finite_nonempty_iff (ha : Stable k ∅ S) (hs : ConstructibleSet S) :
    (pointOrbits k S r).Finite ∧ (pointOrbits k S r).Nonempty ↔
      affineDim S = natDim r ∧ Available k r := by
  rw [ha.orbits_nonempty hs]
  constructor
  · rintro ⟨hf,hd,hav⟩
    have hn := (ha.orbits_finite_iff hs hav).mp hf
    obtain ⟨d,he⟩ := Fibers.affine_nat (Fibers.nonempty_of_dim hd)
    rw [he,natDim_le_natDim] at hn hd
    exact ⟨he.trans (congrArg natDim (by omega)),hav⟩
  rintro ⟨he,hav⟩
  exact ⟨ha.topFinite hs r (by rw [he,natDim_le_natDim]; omega),he.ge,hav⟩

end FiniteHilbert.Parameters
