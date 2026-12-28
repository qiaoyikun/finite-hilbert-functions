import FiniteHilbert.ConjugateIdeal
import FiniteHilbert.TerminalPairing
import FiniteHilbert.ConjugateSquare

/-!
# Coefficient conjugation preserves the pairing in every terminal degree
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
open FiniteHilbert.Parameters FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H K : HF} (σ : ℂ ≃+* ℂ)

set_option synthInstance.maxHeartbeats 80000 in
theorem truncTwist_power (H : HF) (n : ℕ) :
    (power H n).map (truncTwist σ H).toLinearMap = power H n := by
  rw [power,truncTwist,map_restrict,truncAut_power]

def topTwist (H : HF) : W H ≃ₛₗ[(σ : ℂ →+* ℂ)] W H :=
  (truncTwist σ H).ofSubmodules _ _ (truncTwist_power σ H _)

theorem topTwist_val (z : W H) : (topTwist σ H z).val = truncAut σ H z.val := rfl

theorem twist_plane (a : Space H) (z : W H) :
    topTwist σ H z ∈ plane (twistPoint σ a) ↔ z ∈ plane a :=
  mem_transport σ a.J z.val

theorem truncAut_lin (x : Vec (embDim H)) :
    truncAut σ H (lin H x) = lin H (twist σ _ x) := by
  rw [← sum_basis x]
  simp only [map_sum,map_smul,LinearEquiv.map_smulₛₗ,twist_basis,lin_basis,truncAut_smul,
    truncAut_var]
  rfl

theorem twist_purePower (x : Vec (embDim H)) :
    topTwist σ H (purePower H x) = purePower H (twist σ _ x) := by
  apply Subtype.ext
  rw [topTwist_val]
  exact (map_pow _ _ _).trans (congrArg (· ^ lastDegree H) (truncAut_lin σ x))

theorem twist_letters {m n : ℕ} (h : m = n) (x : Vec m) :
    identifyVec h (twist σ _ x) = twist σ _ (identifyVec h x) := by
  cases h
  rfl

theorem power_twist_ext {f g : W H →ₗ[ℂ] ℂ}
    (h : ∀ x, f (topTwist σ H (purePower H x)) = σ (g (purePower H x))) (z : W H) :
    f (topTwist σ H z) = σ (g z) := by
  let l : W H →ₗ[ℂ] ℂ := σ.symm.toSemilinearEquiv.toLinearMap.comp
    (f.comp (topTwist σ H).toLinearMap)
  have he : l = g := power_ext fun x ↦ σ.symm_apply_eq.mpr (h x)
  exact σ.symm_apply_eq.mp (DFunLike.congr_fun he z)

theorem Paired.polar_twist (h : Paired H K) (z : W H) (w : W K) :
    h.polar (topTwist σ H z) (topTwist σ K w) = σ (h.polar z w) := by
  apply power_twist_ext
  intro y
  rw [h.polar_symm,h.polar_symm z]
  apply power_twist_ext
  intro x
  rw [twist_purePower,twist_purePower,h.flip.polar_powers,h.flip.polar_powers,twist_letters,
    SymSq.twist_dual,map_pow]

end FiniteHilbert.Terminal
