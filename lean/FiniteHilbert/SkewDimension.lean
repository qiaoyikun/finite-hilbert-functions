import FiniteHilbert.DiagonalVelocity

/-!
# Endomorphisms skew for a possibly singular diagonal form

Transpose identifies the infinitesimal action on forms with the one on
quadratic relations. This also treats forms of rank zero.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq
open OrbitParam

variable {n : ℕ}

def transposeEnd (n : ℕ) : Endom n →ₗ[ℂ] Endom n :=
  ((dual n).symm.arrowCongr (dual n).symm).toLinearMap.comp Dual.transpose

theorem dual_transposeEnd (T : Endom n) (x y : Vec n) :
    dual n (transposeEnd n T x) y = dual n x (T y) := by
  simp only [transposeEnd,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.arrowCongr_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply,
    Dual.transpose_apply]

theorem transposeEnd_surjective (n : ℕ) : Function.Surjective (transposeEnd n) := by
  intro T
  refine ⟨transposeEnd n T,LinearMap.ext fun x ↦ (dual n).injective (LinearMap.ext fun y ↦ ?_)⟩
  rw [dual_transposeEnd,dual_symm x,dual_transposeEnd,dual_symm y]

def formRate (n r : ℕ) : Endom n →ₗ[ℂ] Space n :=
  (velocity (diagonal n r)).comp (transposeEnd n)

theorem rate_eval (r : ℕ) (T : Endom n) (x : Vec n) :
    quad n (formRate n r T) x = 2 * dotForm n r (T x) x := by
  change evaluateAt x (quad n (velocity (diagonal n r) (transposeEnd n T))) = _
  rw [diagonal_velocity,map_smul,map_smul,map_sum,map_sum,smul_eq_mul,dotForm_apply]
  refine congrArg (fun z : ℂ ↦ 2*z) (Finset.sum_congr rfl fun i _ ↦ ?_)
  split
  · change quad n (mul n _ _) x = _
    rw [quad_mul,dual_transposeEnd,dual_basis,dual_basis]
  simp

abbrev skew (n r : ℕ) := LinearMap.ker (formRate n r)

theorem mem_skew (r : ℕ) (T : Endom n) :
    T ∈ skew n r ↔ ∀ x y, dotForm n r (T x) y + dotForm n r x (T y) = 0 := by
  have h : T ∈ skew n r ↔ ∀ x, dotForm n r (T x) x = 0 := by
    rw [skew,LinearMap.mem_ker]
    constructor
    · intro he x
      have hh := rate_eval r T x
      rw [he,map_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left two_ne_zero
    intro he
    apply quad_injective
    apply QuadraticMap.ext
    intro x
    rw [rate_eval,he,mul_zero,map_zero]
    rfl
  rw [h]
  constructor
  · intro he x y
    have ha := he (x+y)
    simp only [map_add,LinearMap.add_apply,he,zero_add,add_zero,dotForm_symm r (T y) x] at ha
    linear_combination ha
  intro he x
  have ha := he x x
  rwa [dotForm_symm r x (T x),add_self_eq_zero] at ha

theorem skew_dim (n r : ℕ) :
    finrank ℂ (skew n r) + (n+1).choose 2 = n^2 + (n-r+1).choose 2 := by
  have he := (formRate n r).finrank_range_add_finrank_ker
  rw [formRate,LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (transposeEnd_surjective n)),finrank_linearMap,finrank_pi,
    Fintype.card_fin,← sq] at he
  have hd := velocity_rank n r
  unfold skew formRate
  omega

end FiniteHilbert.SymSq
