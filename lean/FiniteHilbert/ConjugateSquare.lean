import FiniteHilbert.QuadraticPairing
import FiniteHilbert.ConjugateLaw

/-!
# Conjugation commutes with multiplication and the canonical polar pairing
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.SymSq

attribute [local instance] RingHomInvPair.of_ringEquiv

variable (σ : ℂ ≃+* ℂ) {n : ℕ}

theorem twist_basis_sym (a : Sym2 (Fin n)) : twist σ _ (basis n a) = basis n a := by
  funext b
  by_cases h : b = a
  · subst b
    simp [basis]
  simp [basis,Pi.single_eq_of_ne h]

theorem twist_mul (x y : Vec n) :
    twist σ _ (mul n x y) = mul n (twist σ _ x) (twist σ _ y) := by
  rw [← sum_basis x,← sum_basis y]
  simp only [map_sum,map_smul,LinearEquiv.map_smulₛₗ,twist_basis,LinearMap.sum_apply,
    LinearMap.smul_apply,mul_basis,twist_basis_sym]

theorem twist_dual (u v : Vec n) :
    dual n (twist σ _ u) (twist σ _ v) = σ (dual n u v) := by
  rw [← sum_basis u]
  simp only [map_sum,map_smul,LinearEquiv.map_smulₛₗ,twist_basis,LinearMap.sum_apply,
    LinearMap.smul_apply,dual_basis,twist_apply,smul_eq_mul,map_mul]
  rfl

private def untwist (f : Dual ℂ (Space n)) : Dual ℂ (Space n) where
  toFun z := σ.symm (f (twist σ _ z))
  map_add' _ _ := by simp
  map_smul' c z := by
    rw [LinearEquiv.map_smulₛₗ,map_smul,smul_eq_mul,map_mul]
    exact congrArg (· * _) (σ.symm_apply_apply c)

theorem twist_polar (z w : Space n) :
    polar n (twist σ _ z) (twist σ _ w) = σ (polar n z w) := by
  have e : untwist σ (polar n (twist σ _ z)) = polar n z := by
    apply squares_ext
    intro x
    have g : untwist σ (polar n (twist σ _ (mul n x x))) = polar n (mul n x x) := by
      apply squares_ext
      intro y
      change σ.symm (polar n (twist σ _ _) (twist σ _ _)) = _
      rw [twist_mul,twist_mul,polar_square,polar_square,quad_mul,quad_mul,twist_dual,
        ← map_mul,σ.symm_apply_apply]
    change σ.symm (polar n (twist σ _ z) (twist σ _ _)) = _
    rw [polar_symm,polar_symm z]
    exact DFunLike.congr_fun g z
  exact σ.symm.injective ((DFunLike.congr_fun e w).trans (σ.symm_apply_apply _).symm)

end FiniteHilbert.SymSq
