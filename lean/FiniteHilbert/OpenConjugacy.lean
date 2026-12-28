import FiniteHilbert.OpenSpectrum
import FiniteHilbert.GenericConjugacy

/-!
# Conjugacy orbits meeting an arbitrary open

Record a whole field-automorphism orbit once as soon as it meets
the given open subset, even if the open itself is not invariant.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Presentation
namespace FiniteHilbert.Parameters

variable {H : HF} {k : Subfield ℂ} {j m d : ℕ} {S U : Set (Classes H)}
    (hs : FixedFamily k ∅ S) (hc : Constructible S) (hi : IsIrreducible S)
    (hj : S ⊆ levelSet H j) (hu : IsOpen U) (hn : (S ∩ U).Nonempty)

include hs in
theorem FixedFamily.saturate_orbits (U : Set (Classes H)) (m : ℕ) :
    familyOrbits k (S ∩ conjugatesOpen k U) m = familyOrbits k (S ∩ U) m := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a,⟨⟨ha,hv⟩,he⟩,rfl⟩
    obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hv
    exact ⟨_,⟨⟨hs _ σ.property a ha,hσ⟩,(σ.property.count_eq _).trans he⟩,
      σ.property.classOrbit_eq a⟩
  rintro _ ⟨a,⟨⟨ha,hv⟩,he⟩,rfl⟩
  exact ⟨a,⟨⟨ha,subset_conjugatesOpen k U hv⟩,he⟩,rfl⟩

include hs hc hi hj hu hn

theorem FixedFamily.open_below (hd : natDim (j + (m+1)) ≤ familyDimension S)
    (hav : Available k m) :
    Nonempty (familyOrbits k (S ∩ U) m ≃ k) := by
  have hv := isOpen_conjugatesOpen k hu
  have hne := hn.mono (Set.inter_subset_inter Set.Subset.rfl (subset_conjugatesOpen k U))
  rw [← hs.saturate_orbits]
  exact (hs.open_inter U).orbits_equiv
    (hc.inter (constructible_locallyClosed hv.isLocallyClosed))
    ((open_code_dimension hi hj hv hne _).mpr hd) hav

theorem FixedFamily.open_last (hd : familyDimension S = natDim (j+m))
    (hav : Available k m) :
    ∃ a ∈ S ∩ U, count k a = m ∧ familyOrbits k (S ∩ U) m = {classOrbit k a} := by
  obtain ⟨a,ha,hm⟩ := (hs.open_spectrum hc hi hj hu hn m).mpr ⟨hd.ge,hav⟩
  have hfull (b) (hb : b ∈ S) (he : count k b = m) :
      natDim (tableMax k b) = lawDim (laws S) := by
    rw [tableMax,he,orbit_shift,show fiberDimension b = j from hj hb,
      ← Nat.add_assoc,Nat.add_comm m,family_shift,hd,natDim_add (_ + _)]
  refine ⟨a,ha,hm,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨a,⟨ha,hm⟩,rfl⟩)⟩
  rintro _ ⟨b,⟨hb,he⟩,rfl⟩
  exact generic_unique hs hc hi hb.1 ha.1 (hfull b hb.1 he) (hfull a ha.1 hm)

end FiniteHilbert.Parameters
