import FiniteHilbert.PointConjugacy
import FiniteHilbert.MinimalSection
import FiniteHilbert.ConjugateLaw
import HilbertModality.FamilyComparison

/-!
# The orbit relation and the orbit dimension strata over a base field
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable (k : Subfield ℂ) {d : ℕ} {H : HF}

/-- Coordinates of radical laws of a prescribed orbit dimension. -/
abbrev locus (H : HF) (j : ℕ) := lawCoordinates '' Xstratum H j

abbrev rel (d : ℕ) := FamilyComparison.orbit d

theorem law_invariant (d : ℕ) : Invariant k (rel d) where
  graph := FamilyComparison.orbit_def _
  refl x := ⟨_,lawOrbit_refl _,lawCoordinates_lawOfCoordinates x⟩
  same := FamilyComparison.orbit_eq
  conjugate σ _ x y hy := by
    obtain ⟨γ,hγ,rfl⟩ := hy
    refine ⟨conjugate σ γ,?_,coord_conjugate _ _⟩
    simpa only [conjugate,lawCoordinates_lawOfCoordinates] using conjugate_orbit σ hγ

theorem fixes_prime (σ : ℂ ≃+* ℂ) : Fixes ⊥ ∅ σ := by
  refine ⟨fun u hu ↦ ?_,fun _ h ↦ h.elim⟩
  obtain ⟨t,rfl⟩ := (show (⊥ : Subfield ℂ) ≤ (algebraMap ℚ ℂ).fieldRange from bot_le) hu
  simp

theorem orbit_dim_fixed (σ : ℂ ≃+* ℂ) (x : LawIndex d → ℂ) :
    affineDim (rel d (σ ∘ x)) = affineDim (rel d x) := by
  letI := prime_countable
  have hσ := fixes_prime σ
  have h := law_invariant ⊥ d
  have he := h.over_point (σ ∘ x)
  rw [Set.range_comp] at he
  exact dim_conjugate (Set.finite_range x) hσ (h.fiber _) (h.fiber _)
    (h.over_point x) he (fun _ ↦ h.conjugate_iff hσ) ⟨x,h.refl x⟩

theorem locus_stable (H : HF) (j : ℕ) : Stable k ∅ (locus H j) := by
  rintro σ _ _ ⟨β,⟨hb,hd⟩,rfl⟩
  refine ⟨conjugate σ β,⟨conjugate_locus σ hb,?_⟩,coord_conjugate _ _⟩
  have he := orbit_dim_fixed σ (lawCoordinates β)
  rw [← coord_conjugate,rel,FamilyComparison.orbit_coord,FamilyComparison.orbit_coord] at he
  exact he.trans hd

theorem locus_spectrum [Countable k] (H : HF) (j r : ℕ) :
    natDim (j+r) ≤ lawDim (Xstratum H j) ↔
      ∃ T, Section k (rel (radicalDim H)) (locus H j) T ∧
        ∃ x ∈ T, trSize k (Set.range x) = r :=
  (law_invariant k _).quotient_spectrum (FamilyComparison.stratum_def H j) (locus_stable k H j)
    (FamilyComparison.stratum_invariant H j) (FamilyComparison.stratum_dim H j) r

end FiniteHilbert.Parameters
