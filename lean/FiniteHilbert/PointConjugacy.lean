import FiniteHilbert.PointSpectrum
import FiniteHilbert.ConjugateRank

/-!
# Dimension and multiplicity under field automorphisms

A positive-rank point already has continuum many conjugates. Conjugate
constructible sets stable over conjugate parameters have equal dimension.
-/

noncomputable section
open HilbertModality Cardinal
namespace FiniteHilbert.Parameters

variable {ι : Type} [Fintype ι] {k : Subfield ℂ} [Countable k]
  {S T : Set (ι → ℂ)} {σ : ℂ ≃+* ℂ} {x : ι → ℂ}

omit [Fintype ι] [Countable k] in
theorem Stable.many (ha : Stable k ∅ S) (hx : x ∈ S)
    (hp : 0 < trSize k (Set.range x)) :
    #ℂ ≤ #↥{y ∈ S | trSize k (Set.range y) = trSize k (Set.range x)} := by
  have hh : ¬ Set.range x ⊆ fieldOf k ∅ := by
    intro h
    have hl := trSize_le_of_subset k Set.finite_empty h
    rw [trSize_empty] at hl
    exact (not_lt.mpr hl) hp
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := Set.not_subset.mp hh
  obtain ⟨U,⟨e⟩,hu⟩ := many_conjugates hi
  choose f hf he using fun t : U ↦ hu t t.property
  let g : U → {y ∈ S | trSize k (Set.range y) = trSize k (Set.range x)} :=
    fun t ↦ ⟨f t ∘ x,ha _ (hf t) _ hx,(hf t).point x⟩
  have hg : Function.Injective g := by
    intro t u h
    have hh : f t (x i) = f u (x i) := congrFun (congrArg Subtype.val h) i
    rw [he,he] at hh
    exact Subtype.ext hh
  exact (mk_congr e).le.trans (mk_le_of_injective hg)

theorem dim_conjugate {B : Set ℂ} (hB : B.Finite) (hσ : Fixes k ∅ σ)
    (hs : ConstructibleSet S) (ht : ConstructibleSet T)
    (ha : Stable k B S) (hb : Stable k (σ '' B) T)
    (h : ∀ x, σ ∘ x ∈ T ↔ x ∈ S) (hne : S.Nonempty) :
    affineDim T = affineDim S := by
  have he (x : ι → ℂ) : σ ∘ (σ.symm ∘ x) = x := funext fun _ ↦ σ.apply_symm_apply _
  obtain ⟨x,hx⟩ := hne
  obtain ⟨d,hd⟩ := Fibers.affine_nat (S := S) ⟨_,hx⟩
  obtain ⟨e,hy⟩ := Fibers.affine_nat (S := T) ⟨_,(h x).mpr hx⟩
  have a := ha.spectrum hB hs
  have b := hb.spectrum (hB.image _) ht
  apply le_antisymm
  · rw [hy,a]
    obtain ⟨y,hyt,rfl⟩ := (b e).mp hy.ge
    exact ⟨σ.symm ∘ y,(h _).mp (by rw [he]; exact hyt),
      by rw [← hσ.rankAt_image B (σ.symm ∘ y),he]⟩
  rw [hd,b]
  obtain ⟨y,hys,rfl⟩ := (a d).mp hd.ge
  exact ⟨_,(h _).mpr hys,hσ.rankAt_image B y⟩

end FiniteHilbert.Parameters
