import FiniteHilbert.OrbitProjection

/-!
# One-coordinate induction for rank-level orbit counts
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι : Type} {k : Subfield ℂ} {S : Set (ι ⊕ Unit → ℂ)} {T U : Set (ι → ℂ)}

/-- At the dimension bound and above there are finitely many orbits. -/
def TopFinite (k : Subfield ℂ) (T : Set (ι → ℂ)) : Prop :=
  ∀ r : ℕ, ¬natDim (r+1) ≤ affineDim T → (pointOrbits k T r).Finite

/-- At each lower attainable rank some coordinate takes cofinitely
many values of the base field. -/
def LowerFull (k : Subfield ℂ) (T : Set (ι → ℂ)) : Prop :=
  ∀ r : ℕ, natDim (r+1) ≤ affineDim T → Available k r →
    ∃ i : ι, ((k : Set ℂ) \ (fun x ↦ x i) '' rankLevel k T r).Finite

theorem TopFinite.union (h : TopFinite k T) (g : TopFinite k U) :
    TopFinite k (T ∪ U) := by
  intro r hn
  rw [affineDim_union,le_max_iff,not_or] at hn
  rw [pointOrbits_union]
  exact (h r hn.1).union (g r hn.2)

theorem LowerFull.mono (h : LowerFull k T) (hs : T ⊆ U)
    (he : affineDim U ≤ affineDim T) : LowerFull k U := by
  intro r hd hr
  obtain ⟨i,hi⟩ := h r (hd.trans he) hr
  exact ⟨i,hi.subset (Set.diff_subset_diff_right (Set.image_mono
    (fun x hx ↦ ⟨hs hx.1,hx.2⟩)))⟩

theorem LowerFull.union (h : LowerFull k T) (g : LowerFull k U) :
    LowerFull k (T ∪ U) := by
  rcases le_total (affineDim U) (affineDim T) with he|he
  · exact h.mono Set.subset_union_left (by rw [affineDim_union,max_eq_left he])
  exact g.mono Set.subset_union_right (by rw [affineDim_union,max_eq_right he])

variable [Fintype ι]

private theorem finite_rank (ha : Stable k ∅ S) {x : ι → ℂ} (hx : x ∈ finiteBase S)
    {z : ℂ} (hz : z ∈ lineFiber S x) :
    trSize k (Set.range (Line.join x z)) = trSize k (Set.range x) := by
  simpa only [rankAt_empty] using
    rankAt_old Set.finite_empty (finite_fiber_algebraic ha hx.2 hz)

theorem TopFinite.lineFinite (h : TopFinite k (finiteBase S)) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) : TopFinite k (above S (finiteBase S)) := by
  intro r hn
  rw [above,affineDim_lineFinite (T := finiteBase S) hs (fun _ hx ↦ hx)] at hn
  apply finite_above ha (h r hn)
  · rintro w ⟨⟨hw,hx⟩,hr⟩
    have hz : w (.inr ()) ∈ lineFiber S (w ∘ Sum.inl) := by
      change Line.join _ _ ∈ S
      rwa [Line.join_proj]
    rw [← finite_rank ha hx hz,Line.join_proj,hr]
  exact fun x hx ↦ (hx.1.2.sep _).image _

theorem TopFinite.lineInfinite (h : TopFinite k (largeBase S)) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) : TopFinite k (above S (largeBase S)) := by
  intro r hn
  rw [above,affineDim_lineInfinite (T := largeBase S) hs (fun _ hx ↦ hx)] at hn
  have hlt (x : ι → ℂ) (hx : x ∈ largeBase S) : trSize k (Set.range x) < r := by
    by_contra! he
    apply hn
    rw [natDim_add]
    exact add_le_add ((natDim_le_natDim.mpr he).trans
      (ha.largeBase.point_bound hs.lineInfinite hx)) le_rfl
  have hb : ¬natDim (r-1+1) ≤ affineDim (largeBase S) := by
    intro he
    apply hn
    rw [natDim_add]
    exact add_le_add ((natDim_le_natDim.mpr (show r ≤ r - 1 + 1 by omega)).trans he) le_rfl
  apply finite_above ha (h _ hb)
  · intro w hw
    have h1 := hlt _ hw.1.2
    have h2 := rankAt_join Set.finite_empty k (w ∘ Sum.inl) (w (.inr ()))
    rw [Line.join_proj,rankAt_empty,rankAt_empty,hw.2] at h2
    omega
  exact fun x hx ↦ (fiberOrbits_subsingleton (hlt x hx.1).ne).finite


omit [Fintype ι] in
private theorem lift_lower {t r : ℕ} (h : LowerFull k T)
    (hd : natDim (t+1) ≤ affineDim T) (hav : Available k t)
    (hl : ∀ x ∈ rankLevel k T t, ∃ z, Line.join x z ∈ rankLevel k (above S T) r) :
    ∃ j, ((k : Set ℂ) \ (fun w ↦ w j) '' rankLevel k (above S T) r).Finite := by
  obtain ⟨i,hi⟩ := h t hd hav
  refine ⟨.inl i,hi.subset (Set.diff_subset_diff_right ?_)⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz⟩ := hl x hx
  exact ⟨_,hz,rfl⟩

theorem LowerFull.lineFinite (h : LowerFull k (finiteBase S)) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) : LowerFull k (above S (finiteBase S)) := by
  intro r hd hav
  rw [above,affineDim_lineFinite (T := finiteBase S) hs (fun _ hx ↦ hx)] at hd
  apply lift_lower h hd hav
  rintro x ⟨hx,he⟩
  obtain ⟨z,hz⟩ := hx.1
  exact ⟨z,⟨hz,hx⟩,(finite_rank ha hx hz).trans he⟩

theorem LowerFull.lineInfinite (h : LowerFull k (largeBase S)) (hs : ConstructibleSet S)
    (ha : Stable k ∅ S) : LowerFull k (above S (largeBase S)) := by
  intro r hd hav
  have hd' : natDim r ≤ affineDim (largeBase S) := by
    obtain ⟨w,_,hw⟩ := Fibers.nonempty_of_dim hd
    obtain ⟨d,he⟩ := Fibers.affine_nat (S := largeBase S) ⟨_,hw⟩
    rw [above,affineDim_lineInfinite (T := largeBase S) hs (fun _ hx ↦ hx),
      he,← natDim_add,natDim_le_natDim] at hd
    rw [he,natDim_le_natDim]
    omega
  cases r with
  | zero =>
    obtain ⟨x,hx,he⟩ := (ha.largeBase.dimension_iff hs.lineInfinite 0).mp ⟨hd',hav⟩
    have hf := (fiber_dichotomy hs x).resolve_left hx
    refine ⟨.inr (),hf.subset ?_⟩
    rintro z ⟨hz,hn⟩ hy
    have hb := rankAt_old (x := x) (z := z) Set.finite_empty (base_le k _ hz)
    simp only [rankAt_empty] at hb
    exact hn ⟨Line.join x z,⟨⟨hy,hx⟩,hb.trans he⟩,rfl⟩
  | succ r =>
    apply lift_lower h hd' (hav.mono (by omega))
    rintro x ⟨hx,he⟩
    obtain ⟨z,hz,ht⟩ := large_fiber_new (k := k) Set.finite_empty hs hx (by simpa [he] using hav)
    have hb := rankAt_new Set.finite_empty ht
    simp only [rankAt_empty,he] at hb
    exact ⟨z,⟨hz,hx⟩,hb⟩

end FiniteHilbert.Parameters
