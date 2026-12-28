import FiniteHilbert.ConstructibleClasses

/-!
# The largest and smallest infinite strata

A fixed algebra length bounds orbit dimensions. Above the largest
infinite stratum there are only finitely many classes. Thus continuum
many classes can have the same strict upper set. Dually for lower sets.
-/

noncomputable section
open HilbertModality Cardinal
namespace FiniteHilbert.Moduli

variable {H : HF}

/-- Choose the first or last infinite stratum of an arbitrary subset.
The order is specified by the function f, e.g. id or OrderDual.toDual. -/
theorem extreme_dim {S : Set (Classes H)} (hi : S.Infinite)
    {α : Type*} [Preorder α] (f : ℕ → α) :
    ∃ j, (S ∩ stratum H j).Infinite ∧ {a ∈ S | f j < f (orbitDimension a)}.Finite := by
  let D := {j | (S ∩ stratum H j).Infinite}
  have hf : D.Finite := by
    refine (dimensions_finite H).subset ?_
    intro i h
    obtain ⟨a,_,ha⟩ := (show (S ∩ stratum H i).Infinite from h).nonempty
    exact ⟨a,ha⟩
  obtain ⟨j,hj,h⟩ := hf.exists_maximalFor f D (infinite_stratum hi)
  refine ⟨j,hj,finite_of_strata _ fun i ↦ ?_⟩
  by_contra hn
  have hi' : i ∈ D := Set.Infinite.mono (fun _ ha ↦ ⟨ha.1.1,ha.2⟩) hn
  obtain ⟨a,⟨_,ha⟩,he⟩ := Set.Infinite.nonempty hn
  have hh : f j < f i := lt_of_lt_of_eq ha (congrArg f he)
  exact hh.not_ge (h hi' hh.le)

theorem extreme_continuum (H : HF) [Infinite (Classes H)]
    {α : Type*} [Preorder α] (f : ℕ → α) :
    ∃ j, Nonempty (stratum H j ≃ ℂ) ∧ {a : Classes H | f j < f (orbitDimension a)}.Finite := by
  obtain ⟨j,hj,h⟩ := extreme_dim (Set.infinite_univ (α := Classes H)) f
  rw [Set.univ_inter] at hj
  exact ⟨j,(constructible_stratum H j).continuum hj,h.subset (fun _ ha ↦ ⟨trivial,ha⟩)⟩


theorem highest_infinite (H : HF) [Infinite (Classes H)] :
    ∃ j, Nonempty (stratum H j ≃ ℂ) ∧
      {b : Classes H | j < orbitDimension b}.Finite := extreme_continuum H id

theorem lowest_infinite (H : HF) [Infinite (Classes H)] :
    ∃ j, Nonempty (stratum H j ≃ ℂ) ∧
      {b : Classes H | orbitDimension b < j}.Finite := extreme_continuum H OrderDual.toDual

private theorem small_union {ι : Type*} {Y : Type*} {s : Set ι} (hs : s.Finite)
    {f : ι → Set Y} {c : Cardinal} (hc : ℵ₀ ≤ c) (h : ∀ i ∈ s, #(f i) < c) :
    #(⋃ i ∈ s, f i) < c := by
  induction s,hs using Set.Finite.induction_on with
  | empty => simpa using (aleph0_pos.trans_le hc)
  | @insert a s ha hs ih =>
    rw [Set.biUnion_insert]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt hc (h a (Set.mem_insert a s))
      (ih (fun i hi ↦ h i (Set.mem_insert_of_mem _ hi))))

/-- A finite partition preserves the continuum in at least one part.
This uses neither the continuum hypothesis nor regularity of the continuum. -/
theorem common_value {S : Set (Classes H)} (he : Nonempty (S ≃ ℂ))
    {Y : Type*} {T : Set Y} (ht : T.Finite) (f : Classes H → Y) (hf : Set.MapsTo f S T) :
    ∃ y ∈ T, Nonempty (↥(S ∩ f ⁻¹' {y}) ≃ ℂ) := by
  let U (y : Y) := S ∩ f ⁻¹' {y}
  have hn : ℵ₀ ≤ lift.{1} #ℂ := by
    simpa using lift_le.mpr (aleph0_le_mk ℂ)
  have hk := lift_mk_eq'.mpr he
  rw [lift_uzero] at hk
  by_contra! h
  have hs : S ⊆ ⋃ y ∈ T, U y := fun a ha ↦ Set.mem_iUnion₂.mpr ⟨f a,hf ha,ha,rfl⟩
  apply hk.not_lt
  refine (mk_le_mk_of_subset hs).trans_lt (small_union ht hn ?_)
  intro y hy
  by_contra! hl
  exact h y hy (lift_mk_eq'.mp (by
    rw [lift_uzero]
    exact le_antisymm ((mk_set_le _).trans (classes_le_complex H)) hl))

theorem stratum_antichain (H : HF) (j : ℕ) :
    IsAntichain (· ≤ ·) (stratum H j) := by
  intro a ha b hb hn he
  have h := dimension_strictMono H (lt_of_le_of_ne he hn)
  exact h.ne ((show orbitDimension a = j from ha).trans hb.symm)

/-- The same finite strict upper set occurs on continuum many incomparable
classes, all with the same orbit dimension. -/
theorem common_upper (H : HF) [Infinite (Classes H)] :
    ∃ (j : ℕ) (S U : Set (Classes H)), Nonempty (S ≃ ℂ) ∧ S ⊆ stratum H j ∧
      IsAntichain (· ≤ ·) S ∧ U.Finite ∧ ∀ a ∈ S, Set.Ioi a = U := by
  obtain ⟨j,he,hf⟩ := highest_infinite H
  obtain ⟨U,hU,h⟩ := common_value he hf.powerset Set.Ioi (by
    intro a ha
    exact Set.mem_powerset (fun b hb ↦ lt_of_eq_of_lt (show orbitDimension a = j from ha).symm
      (dimension_strictMono H hb)))
  exact ⟨j,_,U,h,Set.inter_subset_left,(stratum_antichain H j).subset Set.inter_subset_left,
    hf.subset hU,fun _ ha ↦ ha.2⟩

theorem common_lower (H : HF) [Infinite (Classes H)] :
    ∃ (j : ℕ) (S U : Set (Classes H)), Nonempty (S ≃ ℂ) ∧ S ⊆ stratum H j ∧
      IsAntichain (· ≤ ·) S ∧ U.Finite ∧ ∀ a ∈ S, Set.Iio a = U := by
  obtain ⟨j,he,hf⟩ := lowest_infinite H
  obtain ⟨U,hU,h⟩ := common_value he hf.powerset Set.Iio (by
    intro a ha
    exact Set.mem_powerset (fun b hb ↦ (dimension_strictMono H hb).trans_eq ha))
  exact ⟨j,_,U,h,Set.inter_subset_left,(stratum_antichain H j).subset Set.inter_subset_left,
    hf.subset hU,fun _ ha ↦ ha.2⟩

/-- In an infinite diagram either there are continuum many maxima or one
vertex has continuum many outgoing arrows. These alternatives need not be exclusive. -/
theorem many_targets (H : HF) [Infinite (Classes H)] :
    Nonempty ({a : Classes H // IsMax a} ≃ ℂ) ∨
    ∃ a : Classes H, Nonempty ({b : Classes H // Arrow a b} ≃ ℂ) := by
  obtain ⟨_,S,U,he,_,_,hf,h⟩ := common_upper H
  rcases U.eq_empty_or_nonempty with rfl|hu
  · exact Or.inl (continuum_of_subset (S := {a | IsMax a})
      (fun a ha ↦ Set.Ioi_eq_empty_iff.mp (h a ha)) he)
  obtain ⟨a,ha,hmin⟩ := hf.exists_minimal hu
  refine Or.inr ⟨a,continuum_of_subset (S := {b | Arrow a b}) ?_ he⟩
  intro b hb
  rw [← h b hb] at ha
  refine ⟨ha,fun c hbc hca ↦ hca.not_ge (hmin ?_ hca.le)⟩
  rwa [← h b hb]

end FiniteHilbert.Moduli
