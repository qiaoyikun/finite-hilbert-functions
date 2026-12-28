import FiniteHilbert.TerminalEvaluation

/-!
# A perfect apolar pairing of the two terminal layers
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace FiniteHilbert.Terminal.Paired

variable {H K : HF} (h : Paired H K)

def pairing : W H →ₗ[ℂ] Dual ℂ (W K) where
  toFun z := (h.row z).choose
  map_add' z w := by
    apply power_ext
    intro x
    rw [LinearMap.add_apply,(h.row _).choose_spec,(h.row _).choose_spec,
      (h.row _).choose_spec,map_add]
  map_smul' c z := by
    apply power_ext
    intro x
    rw [LinearMap.smul_apply,(h.row _).choose_spec,(h.row _).choose_spec,map_smul]
    rfl

theorem pairing_power (z : W H) (y : Vec (embDim K)) :
    h.pairing z (purePower K y) = sample (identifyVec h.letters.symm y) z :=
  (h.row z).choose_spec y

theorem pairing_injective : Function.Injective h.pairing := by
  intro z w he
  apply sample_separates
  intro x
  obtain ⟨y,rfl⟩ := (identifyVec h.letters.symm).surjective x
  rw [← h.pairing_power,← h.pairing_power,he]

def polar : W H ≃ₗ[ℂ] Dual ℂ (W K) := by
  have := finiteDimensional_trunc H
  have := finiteDimensional_trunc K
  have he : finrank ℂ (W H) = finrank ℂ (Dual ℂ (W K)) := by
    rw [Subspace.dual_finrank_eq,h.left.size,h.right.size,Nat.add_comm]
  exact LinearEquiv.ofBijective h.pairing ⟨h.pairing_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp h.pairing_injective⟩

theorem polar_power (z : W H) (y : Vec (embDim K)) :
    h.polar z (purePower K y) = sample (identifyVec h.letters.symm y) z :=
  h.pairing_power z y

theorem polar_powers (x : Vec (embDim H)) (y : Vec (embDim K)) :
    h.polar (purePower H x) (purePower K y) =
      (SymSq.dual _ x (identifyVec h.letters.symm y)) ^ lastDegree H := by
  rw [polar_power,sample_power]

theorem polar_symm (z : W H) (w : W K) : h.polar z w = h.flip.polar w z := by
  have he : h.polar.toLinearMap = h.flip.polar.toLinearMap.flip := by
    apply power_ext
    intro x
    apply power_ext
    intro y
    simp only [LinearMap.flip_apply,LinearEquiv.coe_coe,polar_power]
    exact (h.eval_power _ _).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun he z) w

end FiniteHilbert.Terminal.Paired
