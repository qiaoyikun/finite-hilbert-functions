import FiniteHilbert.ExtremeStrata
import FiniteHilbert.ConstructibleLocus
import FiniteHilbert.BoundaryComponents

/-!
# Cardinality of the maximal classes of a constructible union of orbits

In an infinite set of maximal classes, a highest infinite stratum
is still constructible. Applied to an orbit boundary, this gives a
dichotomy for the number of immediate degenerations.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Moduli

variable {H : HF} {S T : Set (Classes H)}

/-- Maximal classes, viewed inside the ambient space. -/
def maxima (S : Set (Classes H)) := {a | Maximal (· ∈ S) a}

def maximaEquiv (S : Set (Classes H)) : ↥(maxima S) ≃ {a : S // IsMax a} where
  toFun a := ⟨⟨a.val,a.property.1⟩,fun b h ↦ a.property.2 b.property h⟩
  invFun a := ⟨a.val.val,a.val.property,fun b hb h ↦ a.property (b := ⟨b,hb⟩) h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On a fixed stratum remove precisely the closures of higher maxima. -/
theorem maxima_stratum (S : Set (Classes H)) (j : ℕ) :
    maxima S ∩ stratum H j = (S ∩ stratum H j) \
      ⋃ a ∈ {a ∈ maxima S | j < orbitDimension a}, Set.Iic a := by
  ext a
  constructor
  · rintro ⟨ha,hj⟩
    refine ⟨⟨ha.1,hj⟩,fun h ↦ ?_⟩
    obtain ⟨b,⟨hb,hb'⟩,hab⟩ := Set.mem_iUnion₂.mp h
    have e : a = b := le_antisymm hab (ha.2 hb.1 hab)
    exact hb'.ne (hj.symm.trans (congrArg orbitDimension e))
  rintro ⟨⟨ha,hj⟩,h⟩
  refine ⟨⟨ha,fun b hb hab ↦ ?_⟩,hj⟩
  by_contra hba
  obtain ⟨c,hc,hbc⟩ := relative_above (⟨b,hb⟩ : S)
  have hac : a < c.val := lt_of_lt_of_le (lt_of_le_not_ge hab hba) hbc
  exact h (Set.mem_iUnion₂.mpr ⟨c.val,⟨((maximaEquiv S).symm ⟨c,hc⟩).property,
    lt_of_eq_of_lt hj.symm (dimension_strictMono H hac)⟩,hac.le⟩)

theorem infinite_maxima_stratum (hs : Constructible S) (hi : (maxima S).Infinite) :
    ∃ j, Constructible (maxima S ∩ stratum H j) ∧ (maxima S ∩ stratum H j).Infinite := by
  obtain ⟨j,hj,h⟩ := extreme_dim hi id
  refine ⟨j,?_,hj⟩
  rw [maxima_stratum]
  exact (hs.inter (constructible_stratum H j)).diff (constructible_closed
    (h.isClosed_biUnion fun a _ ↦ by rw [← closure_singleton]; exact isClosed_closure))


theorem maxima_continuum (hs : Constructible S) (hi : Infinite {a : S // IsMax a}) :
    Nonempty ({a : S // IsMax a} ≃ ℂ) := by
  obtain ⟨_,hc,hu⟩ := infinite_maxima_stratum hs
    (Set.infinite_coe_iff.mp ((maximaEquiv S).infinite_iff.mpr hi))
  obtain ⟨e⟩ := continuum_of_subset Set.inter_subset_left (hc.continuum hu)
  exact ⟨(maximaEquiv S).symm.trans e⟩

theorem target_set (a : Classes H) :
    maxima (Set.Iio a) = {b | Arrow a b} := by
  ext b
  exact ⟨fun h ↦ (max_target (⟨b,h.1⟩ : Set.Iio a)).mp
    ((maximaEquiv _ ⟨b,h⟩).property),fun h ↦
    ((maximaEquiv (Set.Iio a)).symm ((targetMaxima a) ⟨b,h⟩)).property⟩

theorem targets_continuum (a : Classes H) [Infinite (Targets a)] :
    Nonempty (Targets a ≃ ℂ) := by
  obtain ⟨e⟩ := maxima_continuum (constructible_closed (boundary_closed a))
    ((targetMaxima a).infinite_iff.mp inferInstance)
  exact ⟨(targetMaxima a).trans e⟩

theorem targets_iff_no_dense (a : Classes H) :
    Nonempty (Targets a ≃ ℂ) ↔
      ∃ U ∈ irreducibleComponents (Set.Iio a), ∀ b : Set.Iio a, closure {b} ≠ U := by
  have h : Nonempty (Targets a ≃ ℂ) ↔ ¬ Finite (Targets a) :=
    ⟨fun he ↦ not_finite_iff_infinite.mpr (he.some.infinite_iff.mpr inferInstance),
      fun hn ↦ @targets_continuum H a (not_finite_iff_infinite.mp hn)⟩
  simp only [h,finite_targets_iff,not_forall,not_exists,exists_prop,ne_eq]

theorem excess_in_boundary {a : Classes H} {j : ℕ} (hi : S.Infinite)
    (hs : S ⊆ stratum H j) (hb : S ⊆ Set.Iio a) :
    j + 2 ≤ orbitDimension a := by
  have h := lt_of_le_of_lt ((positive_excess hi hs).trans (lawDim_mono (laws_mono hb)))
    (law_boundary_dim a)
  rw [orbitDimension_spec] at h
  exact Nat.succ_le_of_lt (lt_of_not_ge (fun hu ↦ h.not_ge (natDim_le_natDim.mpr hu)))

/-- In particular the codimension-one part of any boundary consists of
only finitely many orbits. -/
theorem finite_drop_one (a : Classes H) :
    {b ∈ Set.Iio a | orbitDimension b + 1 = orbitDimension a}.Finite := by
  by_contra hn
  obtain ⟨j,h⟩ := infinite_stratum hn
  have hd := excess_in_boundary (a := a) h Set.inter_subset_right (fun _ hb ↦ hb.1.1)
  obtain ⟨b,⟨_,he⟩,(hj : orbitDimension b = j)⟩ := h.nonempty
  omega

/-- The infinite case is witnessed by a constructible set of covers,
all of the same dimension drop, necessarily at least two. -/
theorem continuum_drop (a : Classes H) [Infinite (Targets a)] :
    ∃ j, j + 2 ≤ orbitDimension a ∧
      Constructible ({b | Arrow a b} ∩ stratum H j) ∧
      Nonempty (↥({b | Arrow a b} ∩ stratum H j) ≃ ℂ) := by
  obtain ⟨j,hc,hi⟩ := infinite_maxima_stratum (constructible_closed (boundary_closed a))
    (Set.infinite_coe_iff.mp ((maximaEquiv _).infinite_iff.mpr
      ((targetMaxima a).infinite_iff.mp inferInstance)))
  rw [target_set] at hc hi
  exact ⟨j,excess_in_boundary hi Set.inter_subset_right (fun _ hb ↦ hb.1.1),hc,hc.continuum hi⟩

end FiniteHilbert.Moduli
