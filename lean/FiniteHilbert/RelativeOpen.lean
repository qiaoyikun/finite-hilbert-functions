import HilbertModality.Constructible

/-!
# A nonempty open subset of the closure

In a presentation by differences of closed sets, choose a point
belonging to a minimal collection of the first closed sets.
The argument uses no topology on the coefficient field.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

variable {ι : Type} {S T : Set (ι → ℂ)}

private theorem closed_union {J : Type} {C : J → Set (ι → ℂ)}
    (h : ∀ i, AlgebraicSet (C i)) {s : Set J} (hs : s.Finite) :
    AlgebraicSet (⋃ j ∈ s, C j) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [Set.biUnion_empty]; exact algebraic_empty
  | @insert a s _ _ ih => rw [Set.biUnion_insert]; exact (h a).union ih

theorem closure_subset_closed (h : S ⊆ T) (ht : AlgebraicSet T) :
    zeroLocus (vanishingIdeal S) ⊆ T :=
  (zeroLocus_anti_mono (vanishingIdeal_anti_mono h)).trans ht.ge

theorem contains_relative_open (h : ConstructibleSet S) (hne : S.Nonempty) :
    ∃ T, AlgebraicSet T ∧ ¬ S ⊆ T ∧ zeroLocus (vanishingIdeal S) \ T ⊆ S := by
  classical
  obtain ⟨n,C,D,hc,he⟩ := h
  let I (x : ι → ℂ) : Set (Fin n) := {j | x ∈ C j}
  obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := (Set.toFinite (I '' S)).exists_minimal (hne.image I)
  obtain ⟨j,hj,hd⟩ := (he x).mp hx
  let B := ⋃ i ∈ (I x)ᶜ, C i
  have hb : AlgebraicSet B := closed_union (fun i ↦ (hc i).1) (Set.toFinite _)
  have hsub : S ⊆ C j ∪ B := by
    intro y hy
    apply or_iff_not_imp_right.mpr
    intro hn
    have hs : I y ⊆ I x := by
      intro i hi
      by_contra hix
      exact hn (Set.mem_iUnion₂.mpr ⟨i,hix,hi⟩)
    exact hm ⟨y,hy,rfl⟩ hs hj
  have hu := closure_subset_closed hsub ((hc j).1.union hb)
  refine ⟨D j ∪ B,(hc j).2.union hb,?_,?_⟩
  · intro hs
    obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp ((hs hx).resolve_left hd)
    exact hi hi'
  rintro y ⟨hy,hn⟩
  exact (he y).mpr ⟨j,(hu hy).resolve_right (fun h ↦ hn (.inr h)),fun h ↦ hn (.inl h)⟩

theorem strict_boundary (h : ConstructibleSet S) (hne : S.Nonempty) :
    vanishingIdeal S < vanishingIdeal (zeroLocus (vanishingIdeal S) \ S) := by
  refine lt_of_le_not_ge ((le_vanishingIdeal_zeroLocus _).trans
    (vanishingIdeal_anti_mono Set.diff_subset)) ?_
  intro he
  obtain ⟨T,ht,hn,ho⟩ := contains_relative_open h hne
  have hs : zeroLocus (vanishingIdeal S) \ S ⊆ T := by
    rintro x ⟨hx,hm⟩
    by_contra hxt
    exact hm (ho ⟨hx,hxt⟩)
  exact hn (fun _ hx ↦ closure_subset_closed hs ht
    (zeroLocus_anti_mono he (zeroLocus_vanishingIdeal_le S hx)))

end FiniteHilbert.Parameters
