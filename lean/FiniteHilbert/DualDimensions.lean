import FiniteHilbert.DualClasses
import FiniteHilbert.SkewDimension
import FiniteHilbert.QuadraticDerivations

/-!
# Tangent dimensions under quadratic duality

The infinitesimal stabilizers correspond by transposition. This keeps
the presentation dimension fixed even though the two radical dimensions
may differ.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq
open OrbitParam

variable {n q r : ℕ}

theorem polar_action (T : Endom n) (z w : Space n) :
    polar n (action T z) w = polar n z (action (transposeEnd n T) w) := by
  have he : (polar n).toLinearMap.comp (action T) =
      (action (transposeEnd n T)).dualMap.comp (polar n).toLinearMap := by
    apply squares_ext
    intro x
    apply squares_ext
    intro y
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.dualMap_apply,
      action_mul,map_add,LinearMap.add_apply,polar_square,quad_mul]
    rw [polar_symm _ (mul _ (transposeEnd n T y) y),polar_symm _ (mul _ y (transposeEnd n T y)),
      polar_square,polar_square,quad_mul,quad_mul,dual_transposeEnd,dual_symm (T x),dual_symm x]
  exact DFunLike.congr_fun (DFunLike.congr_fun he z) w

theorem transpose_mem {K : Submodule ℂ (Space n)} {T : Endom n}
    (h : T ∈ stabilizer K) : transposeEnd n T ∈ stabilizer (perp K) := by
  intro w hw
  apply (mem_perp _ _).mpr
  intro z hz
  rw [polar_symm,← polar_action,polar_symm]
  exact (mem_perp K _).mp hw _ (h z hz)

theorem stabilizer_le_perp (K : Submodule ℂ (Space n)) :
    finrank ℂ (stabilizer K) ≤ finrank ℂ (stabilizer (perp K)) := by
  have h : (stabilizer K).map (transposeEnd n) ≤ stabilizer (perp K) := by
    rintro _ ⟨T,hT,rfl⟩
    exact transpose_mem hT
  have hl := Submodule.finrank_mono h
  let g := LinearEquiv.ofBijective (transposeEnd n)
    ⟨LinearMap.injective_iff_surjective.mpr (transposeEnd_surjective n),transposeEnd_surjective n⟩
  exact (g.finrank_map_eq (stabilizer K)).symm.le.trans hl

theorem stabilizer_perp (K : Submodule ℂ (Space n)) :
    finrank ℂ (stabilizer (perp K)) = finrank ℂ (stabilizer K) :=
  le_antisymm (by
    have hl := stabilizer_le_perp (perp K)
    rw [perp_perp] at hl
    exact hl) (stabilizer_le_perp K)

variable {a a' : Classes [1,n,q]} {b b' : Classes [1,n,r]}

theorem DualPair.presentation (h : DualPair a b) :
    Presentation.fiberDimension b = Presentation.fiberDimension a := by
  obtain ⟨A,B,ha,hb,hk⟩ := h
  have hA := presentation_dim (surj_of_orbit ha) ha
  have hB := presentation_dim (surj_of_orbit hb) hb
  rw [hk,stabilizer_perp] at hB
  exact Nat.add_right_cancel (hB.trans hA.symm)

theorem DualPair.derivation_shift (h : DualPair a b) :
    derivations b + n*q = derivations a + n*r := by
  obtain ⟨A,B,ha,hb,hk⟩ := h
  rw [derivations_eq b _ hb,derivations_eq a _ ha,derivation_dim (surj_of_orbit hb),
    derivation_dim (surj_of_orbit ha),hk,stabilizer_perp,add_right_comm]

theorem DualPair.drop (h : DualPair a b) (h' : DualPair a' b') :
    orbitDimension b - orbitDimension b' = orbitDimension a - orbitDimension a' := by
  rw [derivation_drop,derivation_drop]
  have := h.derivation_shift
  have := h'.derivation_shift
  omega

end FiniteHilbert.SymSq
