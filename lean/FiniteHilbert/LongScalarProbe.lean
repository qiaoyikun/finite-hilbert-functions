import FiniteHilbert.ScalarProducts

/-!
# Recovering the affine polynomial along a moving transverse vector

The product is defined on every law. Only the comparison with an
ordinary polynomial uses associativity.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.ScalarTail
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable {m : ℕ} {A : LocalModel} {t : Coeff} {B : Frame e d m} {β γ : Law m}

def observe (β : Law m) (x y : Vec m) (z : ℂ) : ℕ → Vec m
  | 0 => β y y
  | i+1 => β (x+z • y) (observe β x y z i)

theorem observe_poly (x : Vec m) {F : Law m → Vec m} (hf : PolyVector F)
    (z : ℂ) (n : ℕ) : PolyVector (fun β ↦ observe β x (F β) z n) := by
  have hw : PolyVector (fun β ↦ x+z • F β) :=
    fun i ↦ (PolyOn.const _ (x i)).add ((PolyOn.const _ z).mul (hf i))
  induction n with
  | zero => exact hf.mul hf
  | succ i ih => exact hw.mul ih

theorem observe_map (g : Vec m ≃ₗ[ℂ] Vec m)
    (hg : ∀ a b, g (β a b) = γ (g a) (g b)) (x y : Vec m) (z : ℂ) (n : ℕ) :
    g (observe β x y z n) = observe γ (g x) (g y) z n := by
  induction n with
  | zero => exact hg _ _
  | succ i ih => rw [observe,hg,ih,map_add,map_smul,observe]

theorem observe_read {f : Vec m →ₗ[ℂ] A.carrier}
    (hf : ∀ a b, f (β a b) = f a * f b) (x y : Vec m) (z : ℂ) (n : ℕ) :
    f (observe β x y z n) = (f y)^2 * (f x + z • f y)^n := by
  induction n with
  | zero => rw [observe,hf,sq,pow_zero,mul_one]
  | succ i ih =>
    rw [observe,hf,ih,map_add,map_smul,pow_succ]
    ring

theorem test_map (g : Vec m ≃ₗ[ℂ] Vec m)
    (hg : ∀ a b, g (β a b) = γ (g a) (g b)) (x : Vec m) (n : ℕ) :
    g (PowerTest x n β) = PowerTest (g x) n γ := by
  induction n with
  | zero => rfl
  | succ i ih => rw [PowerTest,hg,ih,PowerTest]

theorem test_read {f : Vec m →ₗ[ℂ] A.carrier}
    (hf : ∀ a b, f (β a b) = f a * f b) (x : Vec m) (n : ℕ) :
    f (PowerTest x n β) = (f x)^(n+1) := by
  induction n with
  | zero => rw [PowerTest,pow_one]
  | succ i ih => rw [PowerTest,hf,ih,pow_succ' _ (i+1)]

end FiniteHilbert.LongScalar
