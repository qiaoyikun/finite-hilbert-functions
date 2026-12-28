import FiniteHilbert.OrbitDimension
import FiniteHilbert.Cardinality

/-!
# Cardinality of constructible unions of orbits

We use the transversal from HilbertModality on a fixed orbit-dimension
stratum. No family of representatives needs to be chosen algebraically.
-/

noncomputable section
open HilbertModality Cardinal
namespace FiniteHilbert.Moduli

variable {H : HF} {S : Set (Classes H)} {j : ℕ}

def Constructible (S : Set (Classes H)) : Prop :=
  ConstructibleSet (lawCoordinates '' Presentation.laws S)

theorem constructible_classes (H : HF) : Constructible (Set.univ : Set (Classes H)) := by
  rw [Constructible,Presentation.laws_univ]
  exact constructible_X H

def stratum (H : HF) (j : ℕ) : Set (Classes H) :=
  {a | orbitDimension a = j}

theorem orbit_in_laws {a : Classes H} (ha : a ∈ S) :
    orbit a ⊆ Presentation.laws S :=
  Set.subset_iUnion₂_of_subset a ha Set.Subset.rfl

theorem laws_stratum (H : HF) (j : ℕ) :
    Presentation.laws (stratum H j) = Xstratum H j := by
  ext b
  constructor
  · intro h
    refine ⟨Presentation.laws_subset _ h,?_⟩
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp h
    rw [lawOrbit_eq ho]
    exact (orbitDimension_spec a).trans (congrArg natDim ha)
  intro hb
  let c : Locus H := ⟨b,hb.1⟩
  apply (Presentation.mem_laws _ c).mpr
  apply natDim_injective
  rw [← orbitDimension_spec,orbit,lawOrbit_eq (rep_ofLaw_orbit c)]
  exact hb.2

theorem constructible_stratum (H : HF) (j : ℕ) : Constructible (stratum H j) := by
  rw [Constructible,laws_stratum]
  exact FamilyComparison.stratum_def H j

theorem Constructible.inter {T : Set (Classes H)} (hs : Constructible S) (ht : Constructible T) :
    Constructible (S ∩ T) := by
  have he : Presentation.laws (S ∩ T) = Presentation.laws S ∩ Presentation.laws T := by
    ext b
    by_cases h : b ∈ X H
    · let c : Locus H := ⟨b,h⟩
      exact (Presentation.mem_laws _ c).trans (and_congr
        (Presentation.mem_laws S c).symm (Presentation.mem_laws T c).symm)
    exact iff_of_false (fun hb ↦ h (Presentation.laws_subset _ hb))
      (fun hb ↦ h (Presentation.laws_subset _ hb.1))
  rw [Constructible,he,Set.image_inter lawCoordinates_injective]
  exact ConstructibleSet.inter hs ht

theorem positive_excess (hi : S.Infinite) (hs : S ⊆ stratum H j) :
    natDim (j+1) ≤ lawDim (Presentation.laws S) := by
  by_contra hn
  let I := equations (Presentation.laws S)
  have hf := I.finite_minimalPrimes_of_isNoetherianRing
  letI := hf.to_subtype
  have he (a : S) : ∃ p : ↥I.minimalPrimes, p.val ∈ (equations (orbit a.val)).minimalPrimes := by
    obtain ⟨p,hp,hq⟩ := common_minimalPrime_of_full_dimension
      (Set.image_mono (f := lawCoordinates) (orbit_in_laws a.property))
      ((orbitDimension_spec a.val).trans (congrArg natDim (hs a.property))) hn
    exact ⟨⟨p,hq⟩,hp⟩
  choose p hp using he
  apply hi
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective p
  intro a b he
  have hb := he ▸ hp a
  obtain ⟨_,ha,hb⟩ := lawOrbit_inter_of_common_minimalPrime (rep a.val).val (rep b.val).val
    (p b).val hb (hp b)
  have hab := (ofLaw_eq_iff (rep a.val) (rep b.val)).mpr (lawOrbit_trans ha (lawOrbit_symm hb))
  exact Subtype.ext (by simpa only [ofLaw_rep] using hab)

theorem many_of_slice {U : Set (LawIndex (radicalDim H) → ℂ)}
    (hs : U ⊆ lawCoordinates '' Presentation.laws S) (hc : ConstructibleSet U)
    (hd : natDim 1 ≤ affineDim U)
    (hf : ∀ x, (U ∩ FamilyComparison.orbit (radicalDim H) x).Finite) :
    Nonempty (S ≃ ℂ) := by
  have hu : U.Infinite := fun h ↦ Nat.not_succ_le_zero 0
    (natDim_le_natDim.mp (hd.trans (affineDim_le_zero_of_finite h)))
  have he (x : U) : ∃ a : S, x.val ∈ lawCoordinates '' orbit a.val := by
    obtain ⟨b,hb,hx⟩ := hs x.property
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
    exact ⟨⟨a,ha⟩,b,ho,hx⟩
  choose f he using he
  have hfin (a : S) : (f ⁻¹' {a}).Finite := by
    have h := hf (lawCoordinates (rep a.val).val)
    rw [FamilyComparison.orbit_coord] at h
    apply (h.preimage (Set.injOn_of_injective (f := fun x : U ↦ x.val) Subtype.val_injective)).subset
    intro x hx
    exact ⟨x.property,(show f x = a from hx) ▸ he x⟩
  exact continuum_of_finite_fibres hfin (constructible_card hc hu).ge
    ((mk_set_le S).trans (classes_le_complex H))

theorem stratum_continuum (hi : S.Infinite) (hc : Constructible S)
    (hs : S ⊆ stratum H j) : Nonempty (S ≃ ℂ) := by
  have hinv (x) (hx : x ∈ lawCoordinates '' Presentation.laws S) :
      FamilyComparison.orbit (radicalDim H) x ⊆ lawCoordinates '' Presentation.laws S := by
    obtain ⟨b,hb,rfl⟩ := hx
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
    rw [FamilyComparison.orbit_coord,lawOrbit_eq ho]
    exact Set.image_mono (orbit_in_laws ha)
  have hdim (x) (hx : x ∈ lawCoordinates '' Presentation.laws S) :
      affineDim (FamilyComparison.orbit (radicalDim H) x) = natDim j := by
    obtain ⟨b,hb,rfl⟩ := hx
    obtain ⟨a,ha,ho⟩ := Set.mem_iUnion₂.mp hb
    rw [FamilyComparison.orbit_coord,lawOrbit_eq ho]
    exact (orbitDimension_spec a).trans (congrArg natDim (hs ha))
  obtain ⟨U,hU,ht,hd,hf⟩ := Fibers.transversal (FamilyComparison.orbit_def _) hc
    FamilyComparison.orbit_eq FamilyComparison.orbit_symm hinv hdim (positive_excess hi hs)
  exact many_of_slice hU ht hd hf

theorem dimensions_finite (H : HF) : (Set.range (orbitDimension (H := H))).Finite := by
  obtain ⟨n,hn⟩ := exists_law_bound (radicalDim H)
  refine (Set.finite_Iic n).subset ?_
  rintro _ ⟨a,rfl⟩
  exact natDim_le_natDim.mp ((orbitDimension_spec a).ge.trans (hn _))

theorem finite_of_strata (S : Set (Classes H)) (h : ∀ j, (S ∩ stratum H j).Finite) :
    S.Finite :=
  Set.Finite.of_finite_fibers orbitDimension
    ((dimensions_finite H).subset (Set.image_subset_range _ _)) (fun j _ ↦ h j)

theorem infinite_stratum (hi : S.Infinite) : ∃ j, (S ∩ stratum H j).Infinite := by
  by_contra hn
  exact hi (finite_of_strata S fun j ↦ by_contra fun hj ↦ hn ⟨j,hj⟩)

theorem continuum_of_subset {T : Set (Classes H)} (ht : T ⊆ S)
    (he : Nonempty (T ≃ ℂ)) : Nonempty (S ≃ ℂ) := by
  apply lift_mk_eq'.mp
  have h := lift_mk_eq'.mpr he
  rw [lift_uzero] at h ⊢
  exact le_antisymm ((mk_set_le S).trans (classes_le_complex H))
    (h.ge.trans (mk_le_mk_of_subset ht))

/-- All infinite constructible unions have continuum many isomorphism classes. -/
theorem Constructible.continuum (hc : Constructible S) (hi : S.Infinite) :
    Nonempty (S ≃ ℂ) := by
  obtain ⟨j,hj⟩ := infinite_stratum hi
  exact continuum_of_subset Set.inter_subset_left
    (stratum_continuum hj (hc.inter (constructible_stratum H j)) Set.inter_subset_right)

end FiniteHilbert.Moduli
