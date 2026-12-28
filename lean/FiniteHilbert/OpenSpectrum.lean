import FiniteHilbert.ConjugateOpens
import FiniteHilbert.ArbitraryStratum
import FiniteHilbert.FullFamilies
import FiniteHilbert.ParameterMultiplicity

/-!
# Every open part of a fixed irreducible orbit stratum

An arbitrary relatively open condition can involve coefficients outside k.
Replace it by its conjugates. This preserves dimension, and a witness can
be transported back to the original open while keeping its parameter count.
-/

noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {k : Subfield ℂ} {j m : ℕ} {S U : Set (Classes H)}

theorem FixedFamily.open_inter (hs : FixedFamily k ∅ S) (U : Set (Classes H)) :
    FixedFamily k ∅ (S ∩ conjugatesOpen k U) :=
  fun σ hσ a ha ↦ ⟨hs σ hσ a ha.1,fixed_conjugatesOpen k U σ hσ a ha.2⟩

theorem FixedFamily.open_equiv (hs : FixedFamily k ∅ S) (hu : IsOpen U)
    {Y : Type*} [Infinite Y]
    (h : Nonempty (↥{a ∈ S ∩ conjugatesOpen k U | count k a = m} ≃ Y)) :
    Nonempty (↥{a ∈ S ∩ U | count k a = m} ≃ Y) := by
  have hT : FixedFamily k ∅ {a ∈ S | count k a = m} := fun σ hσ a ha ↦
    ⟨hs σ hσ a ha.1,(hσ.count_eq a).trans ha.2⟩
  have he (V : Set (Classes H)) : {a ∈ S ∩ V | count k a = m} =
      V ∩ {a ∈ S | count k a = m} := by
    ext
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff]
    tauto
  rw [he] at h ⊢
  exact conjugates_card k hT hu h

variable (hs : FixedFamily k ∅ S) (hc : Constructible S) (hi : IsIrreducible S)
    (hj : S ⊆ levelSet H j) (hu : IsOpen U) (hn : (S ∩ U).Nonempty)

include hi hj hu hn in
theorem open_code_dimension (m : ℕ) :
    natDim m ≤ affineDim (code '' (S ∩ U)) ↔ natDim (j+m) ≤ familyDimension S := by
  have hd := (dense_in_iff Set.inter_subset_left hi).mp
    (subset_closure_inter_of_isPreirreducible_of_isOpen hi.2 hu hn)
  rw [remove_fiber (Set.inter_subset_left.trans hj),hd]

include hs hc hi hj hu hn

theorem FixedFamily.open_spectrum (m : ℕ) :
    (∃ a ∈ S ∩ U, count k a = m) ↔ natDim (j+m) ≤ familyDimension S ∧ Available k m := by
  have hv := isOpen_conjugatesOpen k hu
  have hl : S ∩ U ⊆ S ∩ conjugatesOpen k U :=
    Set.inter_subset_inter Set.Subset.rfl (subset_conjugatesOpen k U)
  rw [← open_code_dimension hi hj hv (hn.mono hl),
    (hs.open_inter U).code_dimension_iff (hc.inter
      (constructible_locallyClosed hv.isLocallyClosed))]
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a,hl ha,he⟩
  rintro ⟨a,⟨ha,hv⟩,he⟩
  obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hv
  exact ⟨_,⟨hs _ σ.property a ha,hσ⟩,(σ.property.count_eq a).trans he⟩

theorem FixedFamily.open_positive (hm : 0 < m) :
    Nonempty (↥{a ∈ S ∩ U | count k a = m} ≃ ℂ) ↔
      natDim (j+m) ≤ familyDimension S ∧ Available k m := by
  rw [← hs.open_spectrum hc hi hj hu hn]
  constructor
  · rintro ⟨e⟩
    exact ⟨_,(e.symm 0).property⟩
  rintro ⟨a,ha,he⟩
  apply hs.open_equiv hu
  exact (hs.open_inter U).positive_equiv hm
    ⟨a,⟨ha.1,subset_conjugatesOpen k U ha.2⟩,he⟩

theorem FixedFamily.open_zero (hd : natDim (j+1) ≤ familyDimension S) :
    Nonempty (↥{a ∈ S ∩ U | count k a = 0} ≃ k) := by
  apply hs.open_equiv hu
  apply (hs.open_inter U).zero_equiv (Set.empty_subset _)
    (hc.inter (constructible_locallyClosed (isOpen_conjugatesOpen k hu).isLocallyClosed))
  have hl := (open_code_dimension hi hj hu hn 1).mpr hd
  apply Set.Infinite.mono (Set.inter_subset_inter Set.Subset.rfl (subset_conjugatesOpen k U))
  intro hf
  exact Nat.not_succ_le_zero 0 (natDim_le_natDim.mp
    (hl.trans (affineDim_le_zero_of_finite (hf.image code))))

end FiniteHilbert.Parameters
