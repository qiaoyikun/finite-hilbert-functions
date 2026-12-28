import FiniteHilbert.TightGrading
import FiniteHilbert.BinaryProfiles
import FiniteHilbert.BinaryGrading
import FiniteHilbert.FiniteLowerLevels

/-!
# Exact presentation orbit dimensions and modality in every binary degree
-/

noncomputable section
open HilbertModality FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms

open FiniteHilbert.Presentation
variable {d : ℕ}

theorem fiber_level (hd : 2 ≤ d) (x : Classes (relations d)) :
    fiberDimension x = level (single hd) x := by
  let h := single hd
  have hm (a : Classes (relations d)) : 1 ≤ fiberDimension a ∧
      fiberDimension a ≤ 1 + (min 3 (deg (suffix d)) - 1) := by
    rw [deg_suffix hd]
    have := bounds hd a
    omega
  have he := (steps h).rigid (index_min h) (index_max h) hm x
  have hp : 0 < level h x := lt_min (by decide) (distinct_pos (deg_pos _) _)
  rw [he,index,Nat.add_sub_of_le hp]

theorem fiber_algebra (hd : 2 ≤ d) (u : Vec (deg (suffix d))) :
    fiberDimension (algebra (single hd) u) = min 3 (distinct u) := by
  rw [fiber_level hd,level_algebra]

theorem low_finite (hd : 2 ≤ d) :
    {a : Classes (relations d) | fiberDimension a < min 3 d}.Finite := by
  let h := single hd
  refine ((Set.finite_singleton (P h)).union
    ((Set.finite_Icc 1 (d / 2)).image (B h))).subset ?_
  intro a ha
  obtain ⟨u,rfl⟩ := algebra_surjective h a
  change fiberDimension (algebra (single hd) u) < min 3 d at ha
  rw [fiber_algebra hd] at ha
  have := distinct_pos (deg_pos _) u
  by_cases he : distinct u = 1
  · exact .inl ((pure_iff h).mpr he)
  obtain ⟨k,hk,hb⟩ := pair_exists h (u := u) (by omega)
  rw [deg_suffix hd] at hk
  exact .inr ⟨k,hk,hb.symm⟩

theorem maximal_dimension (hd : 2 ≤ d) :
    (levelSet (relations d) (min 3 d)).Nonempty ∧
      familyDimension (levelSet (relations d) (min 3 d)) = natDim d :=
  top_full (dimension hd) (min_le_right _ _) (fun a ↦ (bounds hd a).2) (low_finite hd)

theorem modality (hd : 2 ≤ d) : ModalityExactly (relations d) (d-3) := by
  rw [show d-3 = d - min 3 d by omega]
  exact modality_finite_lower (dimension hd) (min_le_right _ _)
    (fun a ↦ (bounds hd a).2) (low_finite hd)

theorem both_modalities (hd : 2 ≤ d) :
    ModalityExactly (profile 2 d d) (d-3) ∧ ModalityExactly (profile 2 d 1) (d-3) :=
  ⟨relations_eq hd ▸ modality hd, ((duality hd).exactly_iff _).mp (modality hd)⟩

end FiniteHilbert.BinaryForms
