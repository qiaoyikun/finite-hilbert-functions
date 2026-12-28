import FiniteHilbert.ConjugateDegree
import FiniteHilbert.ConjugateRank

/-!
# Field automorphism orbits of points of fixed coordinate rank

These are sets of points, with no choice of orbit representatives in
the definition. All automorphisms fix the given base pointwise.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι κ : Type} {k : Subfield ℂ} {B : Set ℂ} {σ τ : ℂ ≃+* ℂ}
  {x y : ι → ℂ} {S T : Set (ι → ℂ)} {r : ℕ}

theorem Fixes.refl (k : Subfield ℂ) (B : Set ℂ) : Fixes k B (RingEquiv.refl ℂ) :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem Fixes.trans (h : Fixes k B σ) (g : Fixes k B τ) : Fixes k B (σ.trans τ) :=
  ⟨fun z hz ↦ (congrArg τ (h.1 z hz)).trans (g.1 z hz),
    fun z hz ↦ (congrArg τ (h.2 z hz)).trans (g.2 z hz)⟩

theorem mem_conjugates (k : Subfield ℂ) (x : ι → ℂ) : x ∈ conjugates k x :=
  ⟨_,Fixes.refl k ∅,rfl⟩

theorem Fixes.conjugates_eq (h : Fixes k B σ) (x : ι → ℂ) :
    conjugates k (σ ∘ x) = conjugates k x := by
  have he := h.mono (Set.empty_subset _)
  apply Set.Subset.antisymm
  · rintro _ ⟨τ,hτ,rfl⟩
    exact ⟨_,he.trans hτ,rfl⟩
  rintro _ ⟨τ,hτ,rfl⟩
  exact ⟨_,he.symm.trans hτ,funext fun i ↦ congrArg τ (σ.symm_apply_apply (x i))⟩

theorem conjugates_eq_iff :
    conjugates k x = conjugates k y ↔ y ∈ conjugates k x := by
  refine ⟨fun he ↦ he.symm ▸ mem_conjugates k y,?_⟩
  rintro ⟨σ,hσ,rfl⟩
  exact (hσ.conjugates_eq x).symm

theorem conjugates_comp (k : Subfield ℂ) (x : ι → ℂ) (f : κ → ι) :
    conjugates k (x ∘ f) = (fun z ↦ z ∘ f) '' conjugates k x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨σ,hσ,rfl⟩
    exact ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
  exact ⟨σ,hσ,rfl⟩

def rankLevel (k : Subfield ℂ) (S : Set (ι → ℂ)) (r : ℕ) : Set (ι → ℂ) :=
  {x ∈ S | trSize k (Set.range x) = r}

def pointOrbits (k : Subfield ℂ) (S : Set (ι → ℂ)) (r : ℕ) :=
  conjugates k '' rankLevel k S r

theorem pointOrbits_nonempty :
    (pointOrbits k S r).Nonempty ↔ ∃ x ∈ S, trSize k (Set.range x) = r :=
  Set.image_nonempty

theorem pointOrbits_union (k : Subfield ℂ) (S T : Set (ι → ℂ)) (r : ℕ) :
    pointOrbits k (S ∪ T) r = pointOrbits k S r ∪ pointOrbits k T r := by
  unfold pointOrbits
  rw [← Set.image_union]
  exact congrArg _ (Set.ext fun _ ↦ or_and_right)

end FiniteHilbert.Parameters
