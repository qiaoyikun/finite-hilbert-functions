import HilbertModality.PolyCoords
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Differentials of polynomials via the dual numbers

Evaluation at x + εh, with ε² = 0, gives the directional derivative
as the coefficient of ε. No analytic differentiability hypothesis is
needed.
-/

noncomputable section
open MvPolynomial TrivSqZeroExt
namespace FiniteHilbert.Tangent

abbrev Polys (ι : Type) := MvPolynomial ι ℂ

variable {ι κ : Type}

def lift (x h : ι → ℂ) : Polys ι →ₐ[ℂ] TrivSqZeroExt ℂ ℂ :=
  aeval fun i ↦ (x i,h i)

theorem lift_fst (x h : ι → ℂ) (p : Polys ι) : (lift x h p).fst = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [lift,aeval_C,eval_C]; rfl
  | add p q hp hq => rw [map_add,fst_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,fst_mul,hp,map_mul,eval_X,lift,aeval_X]; rfl

def direction (x h : ι → ℂ) (p : Polys ι) : ℂ := (lift x h p).snd

variable (x h : ι → ℂ) (p q : Polys ι)

theorem direction_C (c : ℂ) : direction x h (C c) = 0 := by
  rw [direction,lift,aeval_C]
  rfl

theorem direction_X (i : ι) : direction x h (X i) = h i := by
  rw [direction,lift,aeval_X]
  rfl

theorem direction_zero : direction x h 0 = 0 := by
  rw [direction,map_zero,snd_zero]

theorem direction_add : direction x h (p+q) = direction x h p + direction x h q := by
  rw [direction,map_add,snd_add]
  rfl

theorem direction_mul : direction x h (p*q) =
    eval x p * direction x h q + direction x h p * eval x q := by
  rw [direction,map_mul,snd_mul,lift_fst,lift_fst,MulOpposite.smul_eq_mul_unop]
  rfl

theorem direction_linear :
    ∃ D : (ι → ℂ) →ₗ[ℂ] ℂ, ∀ v, D v = direction x v p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp [direction_C]⟩
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨f+g,fun v ↦ by rw [LinearMap.add_apply,hf,hg,direction_add]⟩
  | mul_X p i hp =>
    obtain ⟨f,hf⟩ := hp
    refine ⟨eval x p • (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ) + x i • f,fun v ↦ ?_⟩
    rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,hf,direction_mul,
      direction_X,eval_X,mul_comm _ (x i)]
    rfl

def differential (F : κ → Polys ι) (x : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) :=
  LinearMap.pi fun i ↦ (direction_linear x (F i)).choose

theorem differential_apply (F : κ → Polys ι) (i : κ) :
    differential F x h i = direction x h (F i) :=
  (direction_linear x (F i)).choose_spec h

theorem mem_ker (F : κ → Polys ι) :
    h ∈ LinearMap.ker (differential F x) ↔ ∀ i, direction x h (F i) = 0 := by
  simp only [LinearMap.mem_ker,funext_iff,differential_apply,Pi.zero_apply]

end FiniteHilbert.Tangent
