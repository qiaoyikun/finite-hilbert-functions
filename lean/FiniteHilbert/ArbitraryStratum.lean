import FiniteHilbert.StratumIdentity
import FiniteHilbert.TupleOrbitDimension

/-!
# Dimension formula on arbitrary unions of equidimensional orbits

Enlarge a set of classes either by closing its image in the space of
invariants or by closing it in the quotient topology. In both cases keep
the orbit dimension fixed. These two constructible families give the two
bounds without any constructibility assumption on the original set.
-/

noncomputable section
open HilbertModality MvPolynomial FiniteHilbert.Parameters FiniteHilbert.Presentation
namespace FiniteHilbert.Moduli

variable {H : HF} {S : Set (Classes H)} {j : ℕ}

theorem remove_orbit (hj : S ⊆ stratum H j) (m : ℕ) :
    natDim m ≤ affineDim (code '' S) ↔ natDim (j + m) ≤ lawDim (laws S) := by
  have hc := constructible_stratum H j
  constructor
  · intro hm
    let T := stratum H j ∩ closure S
    have ht : Constructible T := hc.inter (constructible_closed isClosed_closure)
    have he : S ⊆ T := Set.subset_inter hj subset_closure
    have hd := (ht.remove_orbit Set.inter_subset_left m).mp
      (hm.trans (affineDim_mono (Set.image_mono he)))
    exact (hd.trans (lawDim_mono (laws_mono Set.inter_subset_right))).trans_eq
      (lawDim_closure_classes S)
  intro hm
  let Z := zeroLocus (vanishingIdeal (code '' S))
  let T := stratum H j ∩ code ⁻¹' Z
  have ht : Constructible T :=
    hc.inter (constructible_code_test (algebraic_zeroLocus _).constructible)
  have he : S ⊆ T := Set.subset_inter hj
    (Set.image_subset_iff.mp (zeroLocus_vanishingIdeal_le _))
  have hd := (ht.remove_orbit Set.inter_subset_left m).mpr
    (hm.trans (lawDim_mono (laws_mono he)))
  have hz : code '' T ⊆ Z := Set.image_subset_iff.mpr Set.inter_subset_right
  exact (hd.trans (affineDim_mono hz)).trans_eq (closure_dimension _)

theorem laws_dimension (hj : S ⊆ stratum H j) :
    lawDim (laws S) = natDim j + affineDim (code '' S) := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp [lawDim,laws,affineDim_empty]
  obtain ⟨m,hm⟩ := Fibers.affine_nat (hne.image code)
  obtain ⟨d,hd⟩ := lawDim_eq_nat (laws_nonempty hne)
  have hl := (remove_orbit hj m).mp hm.ge
  have hu : ¬ natDim (j + (m+1)) ≤ lawDim (laws S) := by
    rw [← remove_orbit hj,hm,natDim_le_natDim]
    omega
  rw [hd,natDim_le_natDim] at hl hu
  rw [hd,hm,← natDim_add,show d = j + m by omega]

theorem presentations_dimension (hj : S ⊆ levelSet H j) :
    familyDimension S = natDim j + affineDim (code '' S) := by
  have h : S ⊆ stratum H (j + offset H) := fun a ha ↦
    (orbit_shift a).trans (congrArg (· + offset H) (hj ha))
  have he := laws_dimension h
  rw [family_shift,natDim_add,add_right_comm (natDim j)] at he
  exact add_natDim_injective _ he

theorem remove_fiber (hj : S ⊆ levelSet H j) (m : ℕ) :
    natDim m ≤ affineDim (code '' S) ↔ natDim (j + m) ≤ familyDimension S := by
  rw [presentations_dimension hj,natDim_add,add_comm (natDim j),add_comm (natDim j)]
  have hm : Monotone (fun x : Dim ↦ x + natDim j) := fun _ _ h ↦ add_le_add h le_rfl
  exact (hm.strictMono_of_injective (add_natDim_injective _)).le_iff_le.symm

end FiniteHilbert.Moduli
