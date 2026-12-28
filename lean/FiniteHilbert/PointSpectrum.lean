import FiniteHilbert.SpectrumLines
import HilbertModality.FiberInduction

/-!
# Dimension by transcendence degrees of points

For a constructible subset of complex affine space stable under
automorphisms fixing a subfield and finitely many parameters, the
relative ranks attained are bounded by the dimension and the remaining
transcendence degree. Both bounds together describe the exact range.
For countable subfields the second bound is automatic.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable (k : Subfield ℂ) (B : Set ℂ)

private def Property (ι : Type) : Prop :=
  ∀ S : Set (ι → ℂ), ConstructibleSet S → Stable k B S → Truncated k B S

private theorem relabel {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ih : Property k B ι) : Property k B κ := by
  intro S hs ha n
  let T := (fun x : ι → ℂ ↦ x ∘ e.symm) ⁻¹' S
  have ht : ConstructibleSet T := hs.preimage
    (f := fun x : ι → ℂ ↦ x ∘ e.symm) (fun i ↦ PolyOn.coord id (e.symm i))
  have hb : Stable k B T := fun σ hσ x hx ↦ ha σ hσ (x ∘ e.symm) hx
  have he : (fun x : ι → ℂ ↦ x ∘ e.symm) '' T = S := by
    apply Set.image_preimage_eq
    exact fun x ↦ ⟨x ∘ e, by funext i; simp⟩
  have hd := affineDim_relabel e.symm T
  rw [he] at hd
  rw [hd,ih T ht hb n]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x ∘ e.symm,hx,by rw [rankAt,e.symm.surjective.range_comp,rankAt]⟩
  rintro ⟨x,hx,rfl⟩
  have hx' : x ∘ e ∈ T := by
    change (x ∘ e) ∘ e.symm ∈ S
    rwa [show (x ∘ e) ∘ e.symm = x by funext i; simp]
  exact ⟨_,hx',by rw [rankAt,e.surjective.range_comp,rankAt]⟩

private theorem empty (hB : B.Finite) : Property k B PEmpty := by
  intro S _ _ n
  have hr (x : PEmpty → ℂ) : rankAt k B x = 0 := by simp [rankAt,Set.range_eq_empty]
  constructor
  · rintro ⟨hn,_⟩
    obtain ⟨x,hx⟩ := Fibers.nonempty_of_dim hn
    have h := hn.trans (affineDim_le_zero_of_finite (Set.toFinite _))
    exact ⟨x,hx,(hr x).trans (Nat.eq_zero_of_le_zero (natDim_le_natDim.mp h)).symm⟩
  rintro ⟨x,hx,rfl⟩
  rw [hr, add_zero, ← affineDim_singleton x]
  refine ⟨?_,trSize_available k hB⟩
  exact affineDim_mono (Set.singleton_subset_iff.mpr hx)

variable {B} {ι : Type} [Fintype ι]

private theorem point_spectrum (hB : B.Finite) : Property k B ι := by
  refine Fintype.induction_empty_option (P := fun α _ ↦ Property k B α) ?_ (empty k B hB) ?_ ι
  · intro α β _ e ih
    letI := Fintype.ofEquiv β e.symm
    exact relabel k B e ih
  intro α _ ih
  let e : α ⊕ Unit ≃ Option α :=
    ⟨Sum.elim some (fun _ ↦ none), fun a ↦ Option.elim a (.inr ()) Sum.inl,
      by rintro (a|⟨⟩) <;> rfl, by rintro (_|_) <;> rfl⟩
  apply relabel k B e
  intro S hs ha
  exact spectrum_step (finite_step hB hs ha (ih _ hs.lineFinite ha.finiteBase))
    (large_step hB hs (ih _ hs.lineInfinite ha.largeBase))

variable {k} {S : Set (ι → ℂ)}

theorem Stable.truncated (ha : Stable k B S) (hB : B.Finite) (hs : ConstructibleSet S) :
    Truncated k B S := point_spectrum k hB S hs ha

theorem Stable.dimension_iff (ha : Stable k ∅ S) (hs : ConstructibleSet S) (n : ℕ) :
    natDim n ≤ affineDim S ∧ Available k n ↔ ∃ x ∈ S, trSize k (Set.range x) = n := by
  simpa only [rankAt_empty,trSize_empty,zero_add] using ha.truncated Set.finite_empty hs n

theorem Stable.point_bound (ha : Stable k ∅ S) (hs : ConstructibleSet S) {x : ι → ℂ} (hx : x ∈ S) :
    natDim (trSize k (Set.range x)) ≤ affineDim S :=
  ((ha.dimension_iff hs _).mpr ⟨x,hx,rfl⟩).1

variable [Countable k]

theorem Stable.spectrum (ha : Stable k B S) (hB : B.Finite) (hs : ConstructibleSet S) :
    Spectrum k B S := by
  intro n
  rw [← ha.truncated hB hs, and_iff_left (available_countable k _)]

theorem Stable.dimension (ha : Stable k ∅ S) (hs : ConstructibleSet S) (n : ℕ) :
    natDim n ≤ affineDim S ↔ ∃ x ∈ S, trSize k (Set.range x) = n := by
  simpa only [rankAt_empty] using ha.spectrum Set.finite_empty hs n

end FiniteHilbert.Parameters
