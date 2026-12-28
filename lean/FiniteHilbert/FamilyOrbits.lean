import FiniteHilbert.CodedOrbits
import FiniteHilbert.ClassConjugates
import FiniteHilbert.CodeDimension

/-!
# Field automorphism orbits in families of algebras

Count orbits on isomorphism classes with a prescribed number of
parameters. The coefficient invariant identifies them with point
orbits of equal rank in a constructible set.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {k : Subfield ℂ} {S : Set (Classes H)} {r : ℕ}

def familyOrbits (k : Subfield ℂ) (S : Set (Classes H)) (r : ℕ) :=
  classOrbit k '' {a ∈ S | count k a = r}

def familyOrbitsEquiv (k : Subfield ℂ) (S : Set (Classes H)) (r : ℕ) :
    familyOrbits k S r ≃ pointOrbits k (code '' S) r :=
  codedOrbitsEquiv code_injective (code_rank k) (code_classOrbit k) S r

theorem FixedFamily.orbits_nonempty (ha : FixedFamily k ∅ S) (hs : Constructible S)
    (r : ℕ) : (familyOrbits k S r).Nonempty ↔
      natDim r ≤ affineDim (code '' S) ∧ Available k r :=
  (nonempty_by_code (familyOrbitsEquiv k S r)).trans
    (ha.code_stable.orbits_nonempty (code_constructible_iff.mpr hs) r)

theorem FixedFamily.orbits_finite_iff (ha : FixedFamily k ∅ S) (hs : Constructible S)
    (hav : Available k r) :
    (familyOrbits k S r).Finite ↔ ¬natDim (r+1) ≤ affineDim (code '' S) :=
  (finite_by_code (familyOrbitsEquiv k S r)).trans
    (ha.code_stable.orbits_finite_iff (code_constructible_iff.mpr hs) hav)

theorem FixedFamily.orbits_top (ha : FixedFamily k ∅ S) (hs : Constructible S) :
    (familyOrbits k S r).Finite ∧ (familyOrbits k S r).Nonempty ↔
      affineDim (code '' S) = natDim r ∧ Available k r := by
  rw [finite_by_code (familyOrbitsEquiv k S r),nonempty_by_code (familyOrbitsEquiv k S r)]
  exact ha.code_stable.orbits_finite_nonempty_iff (code_constructible_iff.mpr hs)

theorem FixedFamily.orbits_equiv (ha : FixedFamily k ∅ S) (hs : Constructible S)
    (hd : natDim (r+1) ≤ affineDim (code '' S)) (hav : Available k r) :
    Nonempty (familyOrbits k S r ≃ k) :=
  cardinal_by_code (familyOrbitsEquiv k S r) ha.code_stable
    (code_constructible_iff.mpr hs) hd hav

/-- All conjugacy orbits on classes with exactly r parameters. -/
def orbitsAt (k : Subfield ℂ) (H : HF) (r : ℕ) :=
  classOrbit k '' {a : Classes H | count k a = r}

theorem orbitsAt_eq (k : Subfield ℂ) (H : HF) (r : ℕ) :
    orbitsAt k H r = familyOrbits k (Set.univ : Set (Classes H)) r := by
  simp [orbitsAt,familyOrbits]

private theorem fixed_all (k : Subfield ℂ) (H : HF) :
    FixedFamily k ∅ (Set.univ : Set (Classes H)) := fun _ _ _ _ ↦ trivial

theorem orbitsAt_nonempty (k : Subfield ℂ) (H : HF) (r : ℕ) :
    (orbitsAt k H r).Nonempty ↔ ModalityAtLeast H r ∧ Available k r :=
  Set.image_nonempty.trans (modality_over k H r).symm

theorem modality_atMost_by_orbits (H : HF) (hav : Available k r) :
    ModalityAtMost H r ↔ (orbitsAt k H r).Finite := by
  rw [orbitsAt_eq,(fixed_all k H).orbits_finite_iff (constructible_classes H) hav,
    Set.image_univ,code_modality]
  rfl

theorem orbitsAt_top (k : Subfield ℂ) (H : HF) (r : ℕ) :
    (orbitsAt k H r).Finite ∧ (orbitsAt k H r).Nonempty ↔
      ModalityExactly H r ∧ Available k r := by
  rw [orbitsAt_eq,(fixed_all k H).orbits_top (constructible_classes H),
    Set.image_univ,code_modality_exact]

theorem modality_by_orbits (H : HF) (hav : Available k r) :
    ModalityExactly H r ↔ (orbitsAt k H r).Finite ∧ (orbitsAt k H r).Nonempty := by
  rw [orbitsAt_top,and_iff_left hav]

theorem orbitsAt_equiv (h : ModalityAtLeast H (r+1)) (hav : Available k r) :
    Nonempty (orbitsAt k H r ≃ k) := by
  rw [orbitsAt_eq]
  exact (fixed_all k H).orbits_equiv (constructible_classes H)
    (by rw [Set.image_univ,code_modality]; exact h) hav

end FiniteHilbert.Parameters
