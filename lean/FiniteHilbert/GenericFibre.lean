import FiniteHilbert.InvariantCoordinates
import FiniteHilbert.IndependentTuples
import FiniteHilbert.FamilyOrbits
import FiniteHilbert.LinearCode

/-!
# All top orbits meet one finite fibre

A conjugation-equivariant map to m-space with finite fibres sends
a class of parameter count m to an independent tuple. Conversely
the fibre over any independent tuple meets all these orbits. Its
intersection with an orbit has cardinality given by the relative
degree of the field of moduli.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {H : HF} {m : ℕ} {k : Subfield ℂ} {a b : Classes H}
  {f : Classes H → Fin m → ℂ} {u : Fin m → ℂ}

theorem classOrbit_eq_iff :
    classOrbit k a = classOrbit k b ↔ b ∈ classOrbit k a := by
  rw [← (Set.image_injective.mpr code_injective).eq_iff,code_classOrbit,code_classOrbit,
    conjugates_eq_iff,← code_classOrbit]
  simp [Set.mem_image,code_injective.eq_iff]

theorem Fixes.classOrbit_eq {σ : ℂ ≃+* ℂ} (h : Fixes k ∅ σ) (a : Classes H) :
    classOrbit k (twistOrder σ H a) = classOrbit k a :=
  (classOrbit_eq_iff.mpr ⟨σ,h,rfl⟩).symm

theorem RespectsTwists.orbit_fibre (h : RespectsTwists k f) (a : Classes H) :
    classOrbit k a ∩ {b | f b = f a} = classOrbit (valueField k f a) a := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨σ,hσ,rfl⟩,he⟩
    exact ⟨σ,h.fixes.mpr ⟨hσ,he⟩,rfl⟩
  rintro _ ⟨σ,hσ,rfl⟩
  obtain ⟨hs,he⟩ := h.fixes.mp hσ
  exact ⟨⟨σ,hs,rfl⟩,he⟩

theorem RespectsTwists.fibre_degree (h : RespectsTwists k f)
    (hf : {b | f b = f a}.Finite) :
    Module.finrank (valueField k f a) (moduliExtension (valueField k f a) a) =
      (classOrbit k a ∩ {b | f b = f a}).ncard := by
  rw [h.orbit_fibre]
  exact (classOrbit_degree (hf.subset (h.classOrbit_subset a))).2

theorem RespectsTwists.independent_iff (h : RespectsTwists k f)
    (hf : ∀ y, {a | f a = y}.Finite) (a : Classes H) :
    AlgebraicIndependent k (f a) ↔ count k a = m := by
  rw [← tuple_rank_iff,h.rank (hf _)]

theorem RespectsTwists.top_orbits (h : RespectsTwists k f)
    (hf : ∀ y, {a | f a = y}.Finite) (hu : AlgebraicIndependent k u) :
    orbitsAt k H m = classOrbit k '' {a | f a = u} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨σ,hσ,he⟩ := conjugate_independent ((h.independent_iff hf a).mpr ha) hu
    exact ⟨_,(h σ hσ a).trans he,hσ.classOrbit_eq a⟩
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,(h.independent_iff hf a).mp (by rwa [show f a = u from ha]),rfl⟩

theorem RespectsTwists.generic_finite (h : RespectsTwists k f)
    (hf : ∀ y, {a | f a = y}.Finite) (hu : AlgebraicIndependent k u) :
    (orbitsAt k H m).Finite ∧ (orbitsAt k H m).ncard ≤ {a | f a = u}.ncard := by
  rw [h.top_orbits hf hu]
  exact ⟨(hf _).image _,Set.ncard_image_le (hf _)⟩

theorem RespectsTwists.generic_nonempty (h : RespectsTwists k f)
    (hf : ∀ y, {a | f a = y}.Finite) (hu : AlgebraicIndependent k u) :
    (∃ a, f a = u) ↔ ModalityExactly H m := by
  have hav := (available_tuple k m).mpr ⟨u,hu⟩
  rw [modality_by_orbits H hav,and_iff_right (h.generic_finite hf hu).1,
    h.top_orbits hf hu,Set.image_nonempty]
  rfl

theorem modality_by_finite_map (H : HF) (hav : Available k m) :
    ModalityAtMost H m ↔ ∃ f : Classes H → Fin m → ℂ,
      RespectsTwists k f ∧ ∀ y, {a | f a = y}.Finite := by
  constructor
  · intro hm
    obtain ⟨P,hP⟩ := (modality_linear_iff H _).mp hm
    exact ⟨_,linearCode_respects k H P,hP⟩
  rintro ⟨f,h,hf⟩
  obtain ⟨u,hu⟩ := (available_tuple k m).mp hav
  exact (modality_atMost_by_orbits H hav).mpr (h.generic_finite hf hu).1

end FiniteHilbert.Parameters
